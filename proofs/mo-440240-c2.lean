import OMAStatements.S_mo_440240_c2

open scoped BigOperators
open Polynomial Finset

section Helpers

-- Clean wrapper handling m = n + 1 directly before invoking hsplit
private lemma prod_X_sub_C_coeff' {R : Type} [CommRing R] :
    ∀ (n : ℕ) (x : Fin n → R) (m : ℕ), m ≤ n →
      (∏ j : Fin n, (X - C (x j))).coeff m =
        (-1 : R) ^ (n - m) * OMA.S_mo_440240_c2.elemSym (n - m) x := by
  intro n
  induction n with
  | zero =>
    intro x m hm
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp [OMA.S_mo_440240_c2.elemSym]
  | succ n ih =>
    intro x m hm
    by_cases hmeq : m = n + 1
    · subst hmeq
      by_cases hnt : Nontrivial R
      · let _ : Nontrivial R := hnt
        let Q : R[X] := ∏ j : Fin (n + 1), (X - C (x j))
        have hmon : Q.Monic :=
          Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hdeg : Q.natDegree = n + 1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
          simp
        have hlead : Q.coeff (n + 1) = 1 := by
          rw [← hdeg]
          exact Polynomial.coeff_natDegree.trans hmon.leadingCoeff
        change Q.coeff (n + 1) = _
        rw [hlead]
        simp [OMA.S_mo_440240_c2.elemSym]
      · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
        exact Subsingleton.elim _ _
    · have hmn : m ≤ n := by omega
      rw [Fin.prod_univ_castSucc]
      set P : R[X] := ∏ j : Fin n, (X - C (x j.castSucc))
      set r : R := x (Fin.last n)
      have hmul : (P * (X - C r)).coeff m =
          (if 0 < m then P.coeff (m - 1) else 0) - r * P.coeff m := by
        rw [mul_sub, coeff_sub]
        cases m with
        | zero => simp [mul_comm]
        | succ k => simp [mul_comm]
      rw [hmul]
      have hsplit : OMA.S_mo_440240_c2.elemSym (n + 1 - m) x =
          OMA.S_mo_440240_c2.elemSym (n + 1 - m) (fun j : Fin n => x j.castSucc) +
            r * OMA.S_mo_440240_c2.elemSym (n - m) (fun j : Fin n => x j.castSucc) := by
        unfold OMA.S_mo_440240_c2.elemSym
        set S := (univ : Finset (Fin (n + 1))).powersetCard (n + 1 - m)
        have hpart := (Finset.sum_filter_add_sum_filter_not S
          (fun s => Fin.last n ∈ s) (fun s => ∏ i ∈ s, x i)).symm
        rw [hpart, add_comm]
        congr 1
        · refine Finset.sum_bij
            (fun s _ => s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [S, mem_filter, mem_powersetCard] at hs ⊢
            refine ⟨Finset.subset_univ _, ?_⟩
            have hcard : (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).card = s.card := by
              refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
              · intro a ha; exact Finset.mem_preimage.mp ha
              · intro a _ b _ hab; exact Fin.castSucc_injective n hab
              · intro b hb
                refine Fin.lastCases (motive := fun b => b ∈ s →
                  ∃ a, ∃ _ : a ∈ s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, a.castSucc = b)
                  ?_ ?_ b hb
                · intro hbl; exact (hs.2 hbl).elim
                · intro j hj; exact ⟨j, Finset.mem_preimage.mpr hj, rfl⟩
            rw [hcard, hs.1.2]
          · intro s₁ hs₁ s₂ hs₂ heq
            simp only [S, mem_filter] at hs₁ hs₂
            ext b
            refine Fin.lastCases ?_ ?_ b
            · simp [hs₁.2, hs₂.2]
            · intro j
              have := Finset.ext_iff.mp heq j
              simpa [Finset.mem_preimage] using this
          · intro t ht
            simp only [mem_powersetCard] at ht
            refine ⟨t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, ?_, ?_⟩
            · simp only [S, mem_filter, mem_powersetCard, mem_map, Function.Embedding.coeFn_mk]
              refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩, ?_⟩
              rintro ⟨j, _, hj⟩
              exact Fin.castSucc_ne_last j hj
            · ext j; simp
          · intro s hs
            simp only [S, mem_filter] at hs
            refine (Finset.prod_bij (fun a _ => a.castSucc) ?_ ?_ ?_ ?_).symm
            · intro a ha; exact Finset.mem_preimage.mp ha
            · intro a _ b _ hab; exact Fin.castSucc_injective n hab
            · intro b hb
              refine Fin.lastCases (motive := fun b => b ∈ s →
                ∃ a, ∃ _ : a ∈ s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, a.castSucc = b)
                ?_ ?_ b hb
              · intro hbl; exact (hs.2 hbl).elim
              · intro j hj; exact ⟨j, Finset.mem_preimage.mpr hj, rfl⟩
            · intro a _; rfl
        · rw [Finset.mul_sum]
          refine Finset.sum_bij
            (fun s _ => (s.erase (Fin.last n)).preimage Fin.castSucc
              (Fin.castSucc_injective n).injOn) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [S, mem_filter, mem_powersetCard] at hs ⊢
            refine ⟨Finset.subset_univ _, ?_⟩
            have hcard :
                ((s.erase (Fin.last n)).preimage Fin.castSucc
                  (Fin.castSucc_injective n).injOn).card = (s.erase (Fin.last n)).card := by
              refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
              · intro a ha; exact Finset.mem_preimage.mp ha
              · intro a _ b _ hab; exact Fin.castSucc_injective n hab
              · intro b hb
                refine Fin.lastCases (motive := fun b => b ∈ s.erase (Fin.last n) →
                  ∃ a, ∃ _ : a ∈ (s.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn, a.castSucc = b)
                  ?_ ?_ b hb
                · intro hbl; exact ((Finset.mem_erase.mp hbl).1 rfl).elim
                · intro j hj; exact ⟨j, Finset.mem_preimage.mpr hj, rfl⟩
            rw [hcard, Finset.card_erase_of_mem hs.2, hs.1.2]
            omega
          · intro s₁ hs₁ s₂ hs₂ heq
            simp only [S, mem_filter] at hs₁ hs₂
            ext b
            refine Fin.lastCases ?_ ?_ b
            · simp [hs₁.2, hs₂.2]
            · intro j
              have := Finset.ext_iff.mp heq j
              simpa [Finset.mem_preimage, Fin.castSucc_ne_last] using this
          · intro t ht
            simp only [mem_powersetCard] at ht
            refine ⟨insert (Fin.last n) (t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩), ?_, ?_⟩
            · simp only [S, mem_filter, mem_powersetCard]
              refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
              have hnot : Fin.last n ∉ t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
                simp only [mem_map, Function.Embedding.coeFn_mk]
                rintro ⟨j, _, hj⟩
                exact Fin.castSucc_ne_last j hj
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ht.2]
              omega
            · ext j
              simp [Finset.mem_preimage, Fin.castSucc_ne_last]
          · intro s hs
            simp only [S, mem_filter] at hs
            rw [← Finset.mul_prod_erase s x hs.2]
            congr 1
            refine (Finset.prod_bij (fun a _ => a.castSucc) ?_ ?_ ?_ ?_).symm
            · intro a ha; exact Finset.mem_preimage.mp ha
            · intro a _ b _ hab; exact Fin.castSucc_injective n hab
            · intro b hb
              refine Fin.lastCases (motive := fun b => b ∈ s.erase (Fin.last n) →
                ∃ a, ∃ _ : a ∈ (s.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn, a.castSucc = b)
                ?_ ?_ b hb
              · intro hbl; exact ((Finset.mem_erase.mp hbl).1 rfl).elim
              · intro j hj; exact ⟨j, Finset.mem_preimage.mpr hj, rfl⟩
            · intro a _; rfl
      rw [hsplit]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.lt_irrefl, ↓reduceIte, zero_sub, Nat.sub_zero]
        rw [ih (fun j => x j.castSucc) 0 (Nat.zero_le n)]
        have hgt : OMA.S_mo_440240_c2.elemSym (n + 1) (fun j : Fin n => x j.castSucc) = 0 := by
          unfold OMA.S_mo_440240_c2.elemSym
          have : ((univ : Finset (Fin n)).powersetCard (n + 1)) = ∅ := by
            rw [Finset.powersetCard_eq_empty]; simp
          rw [this, Finset.sum_empty]
        rw [hgt, zero_add, Nat.sub_zero, pow_succ]
        ring
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        rw [if_pos hmpos]
        rw [ih (fun j => x j.castSucc) (m - 1) (by omega)]
        rw [ih (fun j => x j.castSucc) m hmn]
        have hsub1 : n - (m - 1) = n + 1 - m := by omega
        have hpow : (-1 : R) ^ (n + 1 - m) = -((-1 : R) ^ (n - m)) := by
          have : n + 1 - m = (n - m) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hsub1, hpow]
        ring

private lemma missingVandermonde_eq {R : Type} [CommRing R] (n : ℕ) (k : Fin n) (x : Fin n → R) :
    OMA.S_mo_440240_c2.missingVandermonde k x =
      OMA.S_mo_440240_c2.elemSym (n - k.val) x * OMA.S_mo_440240_c2.vandermonde x := by
  let v : Fin (n + 1) → R[X] := Fin.snoc (fun i : Fin n => C (x i)) X
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] := Matrix.vandermonde v
  have hdet1 : M.det = C (OMA.S_mo_440240_c2.vandermonde x) * ∏ i : Fin n, (X - C (x i)) := by
    change (Matrix.vandermonde v).det = _
    rw [Matrix.det_vandermonde, Fin.prod_univ_castSucc]
    have hlast : ∏ j ∈ Finset.Ioi (Fin.last n), (v j - v (Fin.last n)) = 1 := by
      have : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
      rw [this, Finset.prod_empty]
    rw [hlast, mul_one]
    have hsplit : ∀ i : Fin n,
        ∏ j ∈ Finset.Ioi i.castSucc, (v j - v i.castSucc) =
          (X - C (x i)) * ∏ j ∈ Finset.Ioi i, (C (x j) - C (x i)) := by
      intro i
      have hmem : Fin.last n ∈ Finset.Ioi i.castSucc := by simp [Fin.castSucc_lt_last]
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      · simp [v]
      · refine Finset.prod_bij (fun j hj => j.castPred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_Ioi] at hj ⊢
          exact Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hj.2)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := congrArg Fin.castSucc heq
          simpa [Fin.castSucc_castPred] using h1
        · intro j hj
          simp only [Finset.mem_Ioi] at hj
          refine ⟨j.castSucc, ?_, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_Ioi]
          exact ⟨Fin.castSucc_ne_last j, Fin.castSucc_lt_castSucc_iff.mpr hj⟩
        · intro j hj
          simp only [Finset.mem_erase] at hj
          have hvj : v j = C (x (j.castPred hj.1)) := by
            have hsn := Fin.snoc_castSucc (α := fun _ => R[X]) X (fun i : Fin n => C (x i)) (j.castPred hj.1)
            rwa [Fin.castSucc_castPred j hj.1] at hsn
          have hvi : v i.castSucc = C (x i) := Fin.snoc_castSucc _ _ i
          rw [hvj, hvi]
    have hprod_eq : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i.castSucc, (v j - v i.castSucc) =
        (∏ i : Fin n, (X - C (x i))) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (C (x j) - C (x i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsplit i
    rw [hprod_eq, mul_comm]
    congr 1
    unfold OMA.S_mo_440240_c2.vandermonde
    have hmat : Matrix.of (fun i j : Fin n => (x i) ^ j.val) = Matrix.vandermonde x := rfl
    rw [hmat, Matrix.det_vandermonde, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  have hdet2 : M.det.coeff k.val =
      (-1 : R) ^ (n + k.val) * OMA.S_mo_440240_c2.missingVandermonde k x := by
    rw [Matrix.det_succ_row M (Fin.last n), Polynomial.finsetSum_coeff]
    have hterm : ∀ j : Fin (n + 1),
        ((-1 : R[X]) ^ ((Fin.last n).val + j.val) * M (Fin.last n) j *
          (M.submatrix (Fin.last n).succAbove j.succAbove).det).coeff k.val =
        if j = k.castSucc then
          (-1 : R) ^ (n + k.val) * OMA.S_mo_440240_c2.missingVandermonde k x
        else 0 := by
      intro j
      have hMj : M (Fin.last n) j = X ^ j.val := by simp [M, Matrix.vandermonde, v]
      have hsub : (M.submatrix (Fin.last n).succAbove j.succAbove).det =
          C (Matrix.det (Matrix.of fun a b : Fin n => (x a) ^ (j.succAbove b).val)) := by
        have hmat : M.submatrix (Fin.last n).succAbove j.succAbove =
            (C : R →+* R[X]).mapMatrix
              (Matrix.of fun a b : Fin n => (x a) ^ (j.succAbove b).val) := by
          ext a b
          simp [M, Matrix.vandermonde, v, Fin.succAbove_last]
        rw [hmat, ← RingHom.map_det]
      rw [hMj, hsub]
      have hsign : (-1 : R[X]) ^ ((Fin.last n).val + j.val) = C ((-1 : R) ^ (n + j.val)) := by
        simp [Fin.val_last]
      rw [hsign]
      have hrearr : C ((-1 : R) ^ (n + j.val)) * X ^ j.val *
            C (Matrix.det (Matrix.of fun a b : Fin n => (x a) ^ (j.succAbove b).val)) =
          C ((-1 : R) ^ (n + j.val) *
            Matrix.det (Matrix.of fun a b : Fin n => (x a) ^ (j.succAbove b).val)) * X ^ j.val := by
        rw [map_mul]; ring
      rw [hrearr, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = k.castSucc
      · subst hj
        simp only [Fin.val_castSucc, ↓reduceIte]
        congr 1
        unfold OMA.S_mo_440240_c2.missingVandermonde
        congr 1; ext a b
        simp only [Matrix.of_apply]
        congr 1
        unfold OMA.S_mo_440240_c2.colIdx
        by_cases hbk : b.val < k.val
        · rw [if_pos hbk]
          exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt k.castSucc b
            (Fin.castSucc_lt_castSucc_iff.mpr hbk))
        · rw [if_neg hbk]
          have hle : k.castSucc ≤ b.castSucc :=
            Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_not_lt hbk)
          have hsucc := Fin.succAbove_of_le_castSucc k.castSucc b hle
          exact congrArg Fin.val hsucc
      · have hne_val : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        rw [if_neg hne_val, if_neg hj]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ k.castSucc]
    simp
  have hcoeff1 : (C (OMA.S_mo_440240_c2.vandermonde x) * ∏ i : Fin n, (X - C (x i))).coeff k.val =
      (-1 : R) ^ (n - k.val) * OMA.S_mo_440240_c2.elemSym (n - k.val) x *
        OMA.S_mo_440240_c2.vandermonde x := by
    rw [Polynomial.coeff_C_mul, prod_X_sub_C_coeff' n x k.val k.isLt.le]
    ring
  have heq : (-1 : R) ^ (n + k.val) * OMA.S_mo_440240_c2.missingVandermonde k x =
      (-1 : R) ^ (n - k.val) * OMA.S_mo_440240_c2.elemSym (n - k.val) x *
        OMA.S_mo_440240_c2.vandermonde x := by
    rw [← hdet2, hdet1, hcoeff1]
  have hsign_eq : (-1 : R) ^ (n + k.val) = (-1 : R) ^ (n - k.val) := by
    have : n + k.val = (n - k.val) + 2 * k.val := by omega
    rw [this, pow_add, pow_mul]; simp
  have hcancel : (-1 : R) ^ (n - k.val) * (-1 : R) ^ (n - k.val) = 1 := by
    rw [← mul_pow]; simp
  calc OMA.S_mo_440240_c2.missingVandermonde k x
      = (-1 : R) ^ (n - k.val) *
          ((-1 : R) ^ (n + k.val) * OMA.S_mo_440240_c2.missingVandermonde k x) := by
          rw [hsign_eq, ← mul_assoc, hcancel, one_mul]
    _ = (-1 : R) ^ (n - k.val) *
          ((-1 : R) ^ (n - k.val) * OMA.S_mo_440240_c2.elemSym (n - k.val) x *
            OMA.S_mo_440240_c2.vandermonde x) := by rw [heq]
    _ = ((-1 : R) ^ (n - k.val) * (-1 : R) ^ (n - k.val)) *
          (OMA.S_mo_440240_c2.elemSym (n - k.val) x * OMA.S_mo_440240_c2.vandermonde x) := by ring
    _ = OMA.S_mo_440240_c2.elemSym (n - k.val) x * OMA.S_mo_440240_c2.vandermonde x := by
          rw [hcancel, one_mul]

private lemma hasDerivAt_det_col {n : ℕ} (A A' : Fin n → Fin n → ℝ → ℝ) (t : ℝ)
    (hA : ∀ i j : Fin n, HasDerivAt (A i j) (A' i j t) t) :
    HasDerivAt (fun s => Matrix.det (Matrix.of fun i j => A i j s))
      (∑ c : Fin n, Matrix.det (Matrix.of fun i j => if j = c then A' i j t else A i j t)) t := by
  have hexp : (fun s => Matrix.det (Matrix.of fun i j => A i j s)) =
      fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A (σ j) j s := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  have hd : HasDerivAt
      (fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A (σ j) j s)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ c : Fin n, (∏ j ∈ Finset.univ.erase c, A (σ j) j t) * A' (σ c) c t) t := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine HasDerivAt.const_mul _ ?_
    exact HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun j s => A (σ j) j s) (f' := fun j => A' (σ j) j t) (x := t)
      (fun j _ => hA (σ j) j)
  have heq :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ c : Fin n, (∏ j ∈ Finset.univ.erase c, A (σ j) j t) * A' (σ c) c t) =
      (∑ c : Fin n, Matrix.det (Matrix.of fun i j => if j = c then A' i j t else A i j t)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = c then A' (σ j) j t else A (σ j) j t) (Finset.mem_univ c)]
    simp only [↓reduceIte, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [← heq]
  exact hd

private lemma wronskian_deriv_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i j : Fin n,
      HasDerivAt (iteratedDeriv j.val (f i)) (iteratedDeriv (j.val + 1) (f i) t) t) :
    HasDerivAt (OMA.S_mo_440240_c2.wronskian f)
      (OMA.S_mo_440240_c2.missingWronskian ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ f t) t := by
  have h := hasDerivAt_det_col
    (fun i j s => iteratedDeriv j.val (f i) s)
    (fun i j s => iteratedDeriv (j.val + 1) (f i) s)
    t hf
  have hsum :
      (∑ c : Fin n, Matrix.det (Matrix.of fun i j : Fin n =>
        if j = c then iteratedDeriv (j.val + 1) (f i) t else iteratedDeriv j.val (f i) t)) =
      OMA.S_mo_440240_c2.missingWronskian ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ f t := by
    rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    · unfold OMA.S_mo_440240_c2.missingWronskian
      congr 1; ext i j
      simp only [Matrix.of_apply, OMA.S_mo_440240_c2.colIdx]
      by_cases hjm : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      · subst hjm; simp
      · rw [if_neg hjm]
        have hlt : j.val < n - 1 := by
          have := j.isLt
          have : j.val ≠ n - 1 := fun heq => hjm (Fin.ext heq)
          omega
        simp [hlt]
    · intro c _ hc
      have hlt : c.val + 1 < n := by
        have := c.isLt
        have : c.val ≠ n - 1 := fun heq => hc (Fin.ext heq)
        omega
      let c1 : Fin n := ⟨c.val + 1, hlt⟩
      refine Matrix.det_zero_of_column_eq (i := c) (j := c1) (by
        intro heq; have := congrArg Fin.val heq; simp [c1] at this) ?_
      intro i
      have hne : c1 ≠ c := by
        intro heq; have := congrArg Fin.val heq; simp [c1] at this
      simp [c1, hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [← hsum]
  exact h

private def insPerm {n : ℕ} (a : ℕ) : ∀ (d : ℕ), a + d < n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | d + 1, hd => (Equiv.swap ⟨a + d, by omega⟩ ⟨a + d + 1, hd⟩).trans (insPerm a d (by omega))

private lemma insPerm_sign {n : ℕ} (a : ℕ) :
    ∀ (d : ℕ) (hd : a + d < n), Equiv.Perm.sign (insPerm a d hd) = (-1 : ℤˣ) ^ d
  | 0, _ => by simp [insPerm]
  | d + 1, hd => by
    simp only [insPerm, Equiv.Perm.sign_trans]
    have hne : (⟨a + d, by omega⟩ : Fin n) ≠ ⟨a + d + 1, hd⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      change a + d = a + d + 1 at hval
      omega
    rw [Equiv.Perm.sign_swap hne, insPerm_sign a d (by omega), pow_succ, mul_comm]

private lemma insPerm_val {n : ℕ} (a : ℕ) :
    ∀ (d : ℕ) (hd : a + d < n) (j : Fin n),
      (insPerm a d hd j).val =
        if j.val < a then j.val
        else if j.val < a + d then j.val + 1
        else if j.val = a + d then a
        else j.val
  | 0, _, j => by
    simp only [insPerm, Equiv.refl_apply, add_zero]
    split_ifs <;> omega
  | d + 1, hd, j => by
    simp only [insPerm, Equiv.trans_apply]
    rw [insPerm_val a d (by omega)]
    by_cases h1 : j.val = a + d
    · have hj : j = ⟨a + d, by omega⟩ := Fin.ext h1
      rw [hj, Equiv.swap_apply_left]
      dsimp only
      split_ifs <;> omega
    · by_cases h2 : j.val = a + d + 1
      · have hj : j = ⟨a + d + 1, hd⟩ := Fin.ext h2
        rw [hj, Equiv.swap_apply_right]
        dsimp only
        split_ifs <;> omega
      · have hne1 : j ≠ ⟨a + d, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hne2 : j ≠ ⟨a + d + 1, hd⟩ := fun h => h2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        split_ifs <;> omega

private lemma det_updateRow_finset_sum {R : Type} [CommRing R] {n : ℕ} {ι : Type}
    (M : Matrix (Fin n) (Fin n) R) (r : Fin n) (s : Finset ι) (v : ι → Fin n → R) :
    (M.updateRow r (∑ m ∈ s, v m)).det = ∑ m ∈ s, (M.updateRow r (v m)).det := by
  simp_rw [Matrix.det_apply]
  have hrow : ∀ (w : Fin n → R) (σ : Equiv.Perm (Fin n)),
      ∏ i : Fin n, (M.updateRow r w) (σ i) i =
        w (σ⁻¹ r) * ∏ i ∈ Finset.univ.erase (σ⁻¹ r), M (σ i) i := by
    intro w σ
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (M.updateRow r w) (σ i) i)
      (Finset.mem_univ (σ⁻¹ r))]
    congr 1
    · simp [Matrix.updateRow_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : σ i ≠ r := by
        intro heq
        apply (Finset.mem_erase.mp hi).1
        exact (σ.symm_apply_eq.mpr heq.symm).symm
      simp [Matrix.updateRow_apply, hne]
  simp_rw [hrow, Finset.sum_apply, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma det_updateRow_smul_vec {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (r : Fin n) (c : R) (v : Fin n → R) :
    (M.updateRow r (c • v)).det = c * (M.updateRow r v).det := by
  simp_rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrow : ∀ (w : Fin n → R),
      ∏ i : Fin n, (M.updateRow r w) (σ i) i =
        w (σ⁻¹ r) * ∏ i ∈ Finset.univ.erase (σ⁻¹ r), M (σ i) i := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (M.updateRow r w) (σ i) i)
      (Finset.mem_univ (σ⁻¹ r))]
    congr 1
    · simp [Matrix.updateRow_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : σ i ≠ r := by
        intro heq
        apply (Finset.mem_erase.mp hi).1
        exact (σ.symm_apply_eq.mpr heq.symm).symm
      simp [Matrix.updateRow_apply, hne]
  rw [hrow (c • v), hrow v]
  simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  ring

private lemma missingWronskian_of_ode {n : ℕ} (k : Fin n) (a : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hode : ∀ i : Fin n,
      iteratedDeriv n (f i) t + ∑ m : Fin n, a m * iteratedDeriv m.val (f i) t = 0) :
    OMA.S_mo_440240_c2.missingWronskian k f t =
      (-1 : ℝ) ^ (n - k.val) * a k * OMA.S_mo_440240_c2.wronskian f t := by
  have hklt : k.val < n := k.isLt
  have hnpos : 0 < n := by omega
  have hlast_eq : ∀ i : Fin n,
      iteratedDeriv n (f i) t = ∑ m : Fin n, (-a m) * iteratedDeriv m.val (f i) t := by
    intro i
    have hi := hode i
    have : iteratedDeriv n (f i) t = -∑ m : Fin n, a m * iteratedDeriv m.val (f i) t := by linarith
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  let last : Fin n := ⟨n - 1, Nat.sub_lt hnpos Nat.one_pos⟩
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j i => iteratedDeriv (OMA.S_mo_440240_c2.colIdx k j) (f i) t
  have hW_eq : OMA.S_mo_440240_c2.missingWronskian k f t = M.det := by
    unfold OMA.S_mo_440240_c2.missingWronskian
    rw [← Matrix.det_transpose]
    rfl
  rw [hW_eq]
  have hM_upd : M = M.updateRow last (∑ m : Fin n, (-a m) • fun i => iteratedDeriv m.val (f i) t) := by
    ext j i
    by_cases hj : j = last
    · subst hj
      simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M,
        Matrix.of_apply]
      have hc : OMA.S_mo_440240_c2.colIdx k last = n := by
        unfold OMA.S_mo_440240_c2.colIdx
        change (if n - 1 < k.val then n - 1 else n - 1 + 1) = n
        split_ifs <;> omega
      rw [hc, hlast_eq i]
    · rw [Matrix.updateRow_ne hj]
  rw [hM_upd, det_updateRow_finset_sum]
  rw [Finset.sum_eq_single k]
  · rw [det_updateRow_smul_vec]
    let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => iteratedDeriv j.val (f i) t
    let σ : Equiv.Perm (Fin n) := insPerm k.val (n - 1 - k.val) (by omega)
    have hsub : M.updateRow last (fun i => iteratedDeriv k.val (f i) t) = W.submatrix σ id := by
      ext j i
      simp only [Matrix.submatrix_apply, id_eq, W, Matrix.of_apply]
      have hv := insPerm_val k.val (n - 1 - k.val) (by omega) j
      by_cases hj : j = last
      · subst hj
        simp only [Matrix.updateRow_self]
        congr 1
        change k.val = (insPerm k.val (n - 1 - k.val) (by omega) last).val
        rw [hv]
        have hlv : last.val = n - 1 := rfl
        rw [hlv]
        split_ifs <;> omega
      · simp only [Matrix.updateRow_ne hj, M, Matrix.of_apply]
        congr 1
        change OMA.S_mo_440240_c2.colIdx k j = (insPerm k.val (n - 1 - k.val) (by omega) j).val
        rw [hv]
        have hlt : j.val < n - 1 := by
          have := j.isLt
          have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
          omega
        unfold OMA.S_mo_440240_c2.colIdx
        split_ifs <;> omega
    rw [hsub, Matrix.det_permute, insPerm_sign]
    have hWdet : W.det = OMA.S_mo_440240_c2.wronskian f t := by
      unfold OMA.S_mo_440240_c2.wronskian
      rw [← Matrix.det_transpose]
      rfl
    rw [hWdet]
    have hsign : (((-1 : ℤˣ) ^ (n - 1 - k.val) : ℤˣ) : ℝ) = (-1 : ℝ) ^ (n - 1 - k.val) := by
      push_cast; rfl
    rw [hsign]
    have hpow : (-1 : ℝ) ^ (n - k.val) = -((-1 : ℝ) ^ (n - 1 - k.val)) := by
      have : n - k.val = (n - 1 - k.val) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]
    ring
  · intro m _ hm
    rw [det_updateRow_smul_vec]
    let j0 : Fin n := if m.val < k.val then ⟨m.val, by omega⟩ else ⟨m.val - 1, by omega⟩
    have hj0_ne : j0 ≠ last := by
      intro heq
      have hval := congrArg Fin.val heq
      have hlv : last.val = n - 1 := rfl
      rw [hlv] at hval
      by_cases hmk : m.val < k.val
      · have hj0v : j0.val = m.val := by simp [j0, hmk]
        omega
      · have hj0v : j0.val = m.val - 1 := by simp [j0, hmk]
        omega
    have hj0_col : OMA.S_mo_440240_c2.colIdx k j0 = m.val := by
      unfold OMA.S_mo_440240_c2.colIdx
      have hne : m.val ≠ k.val := fun h => hm (Fin.ext h)
      by_cases hmk : m.val < k.val
      · have hj0v : j0.val = m.val := by simp [j0, hmk]
        rw [hj0v, if_pos hmk]
      · have hj0v : j0.val = m.val - 1 := by simp [j0, hmk]
        have hnotlt : ¬ (m.val - 1 < k.val) := by omega
        rw [hj0v, if_neg hnotlt]; omega
    have hzero : (M.updateRow last (fun i => iteratedDeriv m.val (f i) t)).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := j0) (j := last) hj0_ne ?_
      funext i
      simp [Matrix.updateRow_ne hj0_ne, Matrix.updateRow_self, M, hj0_col]
    rw [hzero, mul_zero]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma iteratedDeriv_exp_mul (c : ℝ) :
    ∀ (m : ℕ) (t : ℝ), iteratedDeriv m (fun s => Real.exp (c * s)) t = c ^ m * Real.exp (c * t) := by
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun s => Real.exp (c * s)) = fun s => c ^ m * Real.exp (c * s) :=
      funext ih
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hd2 : HasDerivAt (fun s : ℝ => Real.exp (c * s)) (Real.exp (c * t) * c) t :=
      (Real.hasDerivAt_exp (c * t)).comp t hd1
    have hd : HasDerivAt (fun s : ℝ => c ^ m * Real.exp (c * s))
        (c ^ m * (Real.exp (c * t) * c)) t := hd2.const_mul (c ^ m)
    rw [hd.deriv, pow_succ]
    ring

private lemma missingWronskian_exp {n : ℕ} (k : Fin n) (lam : Fin n → ℝ) (t : ℝ) :
    OMA.S_mo_440240_c2.missingWronskian k (fun i s => Real.exp (lam i * s)) t =
      OMA.S_mo_440240_c2.elemSym (n - k.val) lam *
        OMA.S_mo_440240_c2.wronskian (fun i s => Real.exp (lam i * s)) t := by
  have hm : OMA.S_mo_440240_c2.missingWronskian k (fun i s => Real.exp (lam i * s)) t =
      (∏ i : Fin n, Real.exp (lam i * t)) * OMA.S_mo_440240_c2.missingVandermonde k lam := by
    unfold OMA.S_mo_440240_c2.missingWronskian OMA.S_mo_440240_c2.missingVandermonde
    have hmat : (Matrix.of fun i j : Fin n =>
          iteratedDeriv (OMA.S_mo_440240_c2.colIdx k j) (fun s => Real.exp (lam i * s)) t) =
        Matrix.diagonal (fun i => Real.exp (lam i * t)) *
          Matrix.of fun i j : Fin n => (lam i) ^ OMA.S_mo_440240_c2.colIdx k j := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply,
        iteratedDeriv_exp_mul (lam i) (OMA.S_mo_440240_c2.colIdx k j) t, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hw : OMA.S_mo_440240_c2.wronskian (fun i s => Real.exp (lam i * s)) t =
      (∏ i : Fin n, Real.exp (lam i * t)) * OMA.S_mo_440240_c2.vandermonde lam := by
    unfold OMA.S_mo_440240_c2.wronskian OMA.S_mo_440240_c2.vandermonde
    have hmat : (Matrix.of fun i j : Fin n =>
          iteratedDeriv j.val (fun s => Real.exp (lam i * s)) t) =
        Matrix.diagonal (fun i => Real.exp (lam i * t)) *
          Matrix.of fun i j : Fin n => (lam i) ^ j.val := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply,
        iteratedDeriv_exp_mul (lam i) j.val t, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  rw [hm, hw, missingVandermonde_eq n k lam]
  ring

private lemma mo440240_n3_split (f g h : ℝ → ℝ) (t : ℝ)
    (hf : ∀ i : Fin 3, ∀ j ∈ ({0, 1, 3} : Finset ℕ),
      HasDerivAt (iteratedDeriv j (![f, g, h] i))
        (iteratedDeriv (j + 1) (![f, g, h] i) t) t) :
    HasDerivAt (OMA.S_mo_440240_c2.missingWronskian ⟨2, by decide⟩ ![f, g, h])
      (OMA.S_mo_440240_c2.missingWronskian ⟨1, by decide⟩ ![f, g, h] t +
        Matrix.det (Matrix.of fun i j : Fin 3 =>
          iteratedDeriv (![0, 1, 4] j) (![f, g, h] i) t)) t := by
  have hd := hasDerivAt_det_col
    (fun i j s => iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j) (![f, g, h] i) s)
    (fun i j s => iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j + 1) (![f, g, h] i) s)
    t
    (fun i j => hf i (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j)
      (by fin_cases j <;> simp [OMA.S_mo_440240_c2.colIdx]))
  have hsum :
      (∑ c : Fin 3, Matrix.det (Matrix.of fun i j : Fin 3 =>
        if j = c then
          iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j + 1) (![f, g, h] i) t
        else
          iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j) (![f, g, h] i) t)) =
      OMA.S_mo_440240_c2.missingWronskian ⟨1, by decide⟩ ![f, g, h] t +
        Matrix.det (Matrix.of fun i j : Fin 3 =>
          iteratedDeriv (![0, 1, 4] j) (![f, g, h] i) t) := by
    rw [Fin.sum_univ_three]
    have h0 : Matrix.det (Matrix.of fun i j : Fin 3 =>
        if j = 0 then
          iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j + 1) (![f, g, h] i) t
        else
          iteratedDeriv (OMA.S_mo_440240_c2.colIdx ⟨2, by decide⟩ j) (![f, g, h] i) t) = 0 := by
      refine Matrix.det_zero_of_column_eq (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) ?_
      intro i; simp [OMA.S_mo_440240_c2.colIdx]
    rw [h0, zero_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold OMA.S_mo_440240_c2.missingWronskian
      congr 1; ext i j
      fin_cases j <;> simp [OMA.S_mo_440240_c2.colIdx]
    · congr 1; ext i j
      fin_cases j <;> simp [OMA.S_mo_440240_c2.colIdx]
  rw [← hsum]
  exact hd

private lemma mo440240_parent (f g : ℝ → ℝ) (x f1 f2 g1 g2 : ℝ)
    (hf : HasDerivAt f f1 x) (hf' : HasDerivAt (deriv f) f2 x)
    (hg : HasDerivAt g g1 x) (hg' : HasDerivAt (deriv g) g2 x) :
    HasDerivAt (fun t => f t * deriv g t - g t * deriv f t) (f x * g2 - g x * f2) x := by
  have h1 : HasDerivAt (fun t => f t * deriv g t) (f1 * deriv g x + f x * g2) x := hf.mul hg'
  have h2 : HasDerivAt (fun t => g t * deriv f t) (g1 * deriv f x + g x * f2) x := hg.mul hf'
  have h3 := h1.sub h2
  have hval : (f1 * deriv g x + f x * g2) - (g1 * deriv f x + g x * f2) = f x * g2 - g x * f2 := by
    rw [hf.deriv, hg.deriv]; ring
  rw [hval] at h3
  exact h3

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_440240_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n k x; exact missingVandermonde_eq n k x
  · intro n hn f t hf; exact wronskian_deriv_last hn f t hf
  · intro n k a f t hode; exact missingWronskian_of_ode k a f t hode
  · intro n k lam f t hode
    rw [missingWronskian_of_ode k (fun m => (∏ j : Fin n, (X - C (lam j))).coeff m.val) f t hode]
    rw [prod_X_sub_C_coeff' n lam k.val k.isLt.le]
    have hcancel : (-1 : ℝ) ^ (n - k.val) * (-1 : ℝ) ^ (n - k.val) = 1 := by
      rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ (n - k.val) *
            ((-1 : ℝ) ^ (n - k.val) * OMA.S_mo_440240_c2.elemSym (n - k.val) lam) *
            OMA.S_mo_440240_c2.wronskian f t
        = ((-1 : ℝ) ^ (n - k.val) * (-1 : ℝ) ^ (n - k.val)) *
            (OMA.S_mo_440240_c2.elemSym (n - k.val) lam * OMA.S_mo_440240_c2.wronskian f t) := by
          ring
      _ = OMA.S_mo_440240_c2.elemSym (n - k.val) lam * OMA.S_mo_440240_c2.wronskian f t := by
          rw [hcancel, one_mul]
  · intro n k lam t; exact missingWronskian_exp k lam t
  · intro f g h t hf; exact mo440240_n3_split f g h t hf
  · intro f g x f1 f2 g1 g2 hf hf' hg hg'; exact mo440240_parent f g x f1 f2 g1 g2 hf hf' hg hg'
