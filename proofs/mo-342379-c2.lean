import OMAStatements.S_mo_342379_c2

open scoped BigOperators Matrix ENNReal
open MeasureTheory

namespace OMA_mo_342379_c2_aux

/-! ## Section 1: Basic inner-product, norm, and low-rank matrix lemmas -/

lemma dot_stdBasis_stdBasis {n : ℕ} (i j : Fin n) :
    OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (OMA.S_mo_342379_c2.stdBasis j) =
      if i = j then 1 else 0 := by
  unfold OMA.S_mo_342379_c2.dot OMA.S_mo_342379_c2.stdBasis
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbi : b = i
    · subst hbi; simp [hij]
    · simp [hbi]

lemma mulVec_stdBasis {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (j : Fin n) :
    M.mulVec (OMA.S_mo_342379_c2.stdBasis j) = fun r => M r j := by
  ext r
  simp [Matrix.mulVec, dotProduct, OMA.S_mo_342379_c2.stdBasis]

lemma dot_mulVec_mulVec {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) (y x : Fin n → ℝ) :
    OMA.S_mo_342379_c2.dot (A.mulVec y) (B.mulVec x) =
      OMA.S_mo_342379_c2.dot y ((Aᵀ * B).mulVec x) := by
  unfold OMA.S_mo_342379_c2.dot
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ r : Fin k, (∑ i : Fin n, A r i * y i) * (∑ j : Fin n, B r j * x j)
      = ∑ r : Fin k, ∑ i : Fin n, ∑ j : Fin n, y i * (A r i * B r j) * x j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin k, y i * (A r i * B r j) * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, y i * ∑ j : Fin n, (∑ r : Fin k, A r i * B r j) * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring

lemma l1Norm_stdBasis {n : ℕ} (i : Fin n) :
    OMA.S_mo_342379_c2.l1Norm (OMA.S_mo_342379_c2.stdBasis i) = 1 := by
  unfold OMA.S_mo_342379_c2.l1Norm OMA.S_mo_342379_c2.stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma lInfNorm_eq_one_of_abs_eq_one {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, |v i| = 1) : OMA.S_mo_342379_c2.lInfNorm v = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  unfold OMA.S_mo_342379_c2.lInfNorm
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.sup'_le hne _ fun i _ => (hv i).le
  · have := Finset.le_sup' (f := fun i => |v i|) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    rw [hv ⟨0, by omega⟩] at this; exact this

lemma lInfNorm_stdBasis {n : ℕ} (i : Fin n) :
    OMA.S_mo_342379_c2.lInfNorm (OMA.S_mo_342379_c2.stdBasis i) = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold OMA.S_mo_342379_c2.lInfNorm OMA.S_mo_342379_c2.stdBasis
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun j _ => ?_
    by_cases hji : j = i <;> simp [hji]
  · have := Finset.le_sup' (f := fun j => |if j = i then (1 : ℝ) else 0|) (Finset.mem_univ i)
    simp only [↓reduceIte, abs_one] at this; exact this

lemma finrank_range_mulVec_le {n k : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.map e.symm.toLinearMap (LinearMap.range (Aᵀ * B).mulVecLin)
    Module.finrank ℝ W ≤ k := by
  intro e W
  have hsub : LinearMap.range (Aᵀ * B).mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨B.mulVec x, ?_⟩
    change Aᵀ.mulVec (B.mulVec x) = (Aᵀ * B).mulVec x
    exact Matrix.mulVec_mulVec x Aᵀ B
  calc Module.finrank ℝ W
      ≤ Module.finrank ℝ (LinearMap.range (Aᵀ * B).mulVecLin) :=
        Submodule.finrank_map_le e.symm.toLinearMap _
    _ ≤ Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) :=
        Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (Fin k → ℝ) :=
        LinearMap.finrank_range_le Aᵀ.mulVecLin
    _ = k := by simp

/-- Elementary Eckart-Young lower bound: `‖I - Aᵀ B‖_F^2 ≥ n - k`, proved by completing
the square in an orthonormal basis of `col(Aᵀ B)` (zero SVD needed). -/
lemma eckart_young_rank_bound {n k : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) :
    let M := Aᵀ * B
    (n : ℝ) - (k : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) ^ 2 := by
  intro M
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.map e.symm.toLinearMap (LinearMap.range M.mulVecLin)
  let b := stdOrthonormalBasis ℝ W
  let r := Module.finrank ℝ W
  have hr : r ≤ k := finrank_range_mulVec_le A B
  have hcol : ∀ j : Fin n,
      1 - ∑ s : Fin r, (e (b s).val j) ^ 2 ≤
        ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) ^ 2 := by
    intro j
    let w : W := ⟨e.symm (M.mulVec (OMA.S_mo_342379_c2.stdBasis j)),
      ⟨M.mulVec (OMA.S_mo_342379_c2.stdBasis j), ⟨OMA.S_mo_342379_c2.stdBasis j, rfl⟩, rfl⟩⟩
    let c : Fin r → ℝ := fun s => b.repr w s
    have hw_eq : ∀ i : Fin n, M i j = ∑ s : Fin r, c s * e (b s).val i := by
      intro i
      have hrepr : w = ∑ s : Fin r, c s • b s := (b.sum_repr w).symm
      have hval : (w : EuclideanSpace ℝ (Fin n)) = ∑ s : Fin r, c s • (b s : EuclideanSpace ℝ (Fin n)) := by
        simpa using congr_arg Subtype.val hrepr
      have hi := congr_arg (fun v => e v i) hval
      have hlhs : e w.val i = M i j := by
        change M.mulVec (OMA.S_mo_342379_c2.stdBasis j) i = M i j
        rw [mulVec_stdBasis]
      rw [hlhs] at hi
      simpa [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hnorm_b : ∀ s : Fin r, ∑ i : Fin n, (e (b s).val i) ^ 2 = 1 := by
      intro s
      have hn1 : ‖(b s : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 s
      have hsq : ‖(b s : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i : Fin n, (e (b s).val i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Real.norm_eq_abs, sq_abs, e]
      rw [← hsq, hn1, one_pow]
    have hinner_b : ∀ s t : Fin r,
        ∑ i : Fin n, e (b s).val i * e (b t).val i = if s = t then 1 else 0 := by
      intro s t
      have ho : inner ℝ (b s) (b t) = if s = t then 1 else 0 := by
        by_cases hst : s = t
        · subst hst; simp [b.orthonormal.1]
        · simp [hst, b.orthonormal.2 hst]
      have hio : inner ℝ (b s).val (b t).val = ∑ i : Fin n, e (b s).val i * e (b t).val i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, e]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← hio, ← Submodule.coe_inner]
      exact ho
    have hsum_w : ∑ i : Fin n, (M i j) ^ 2 = ∑ s : Fin r, (c s) ^ 2 := by
      calc ∑ i : Fin n, (M i j) ^ 2
          = ∑ i : Fin n, (∑ s : Fin r, c s * e (b s).val i) * (∑ t : Fin r, c t * e (b t).val i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [sq, hw_eq i]
        _ = ∑ s : Fin r, ∑ t : Fin r, c s * c t * (∑ i : Fin n, e (b s).val i * e (b t).val i) := by
            calc _ = ∑ i : Fin n, ∑ s : Fin r, ∑ t : Fin r,
                    c s * c t * (e (b s).val i * e (b t).val i) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ => by ring
              _ = ∑ s : Fin r, ∑ t : Fin r, ∑ i : Fin n,
                    c s * c t * (e (b s).val i * e (b t).val i) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
                    (Finset.mul_sum _ _ _).symm
        _ = ∑ s : Fin r, (c s) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [hinner_b]
            rw [Finset.sum_eq_single s]
            · simp [sq]
            · intro t _ hts; simp [hts.symm]
            · intro h; exact (h (Finset.mem_univ s)).elim
    have hexp : ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) ^ 2 =
        1 - 2 * M j j + ∑ i : Fin n, (M i j) ^ 2 := by
      have h1 : ∀ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) ^ 2 =
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 - 2 * (1 : Matrix (Fin n) (Fin n) ℝ) i j * M i j +
            (M i j) ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ha : ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hb : ∑ i : Fin n, 2 * (1 : Matrix (Fin n) (Fin n) ℝ) i j * M i j = 2 * M j j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [ha, hb]
    rw [hexp, hsum_w, hw_eq j]
    have hsq_nonneg : 0 ≤ ∑ s : Fin r, (c s - e (b s).val j) ^ 2 :=
      Finset.sum_nonneg fun s _ => sq_nonneg _
    have hdiff : ∑ s : Fin r, (c s - e (b s).val j) ^ 2 =
        ∑ s : Fin r, (c s) ^ 2 - 2 * ∑ s : Fin r, c s * e (b s).val j +
          ∑ s : Fin r, (e (b s).val j) ^ 2 := by
      simp_rw [show ∀ s : Fin r, (c s - e (b s).val j) ^ 2 =
        (c s) ^ 2 - 2 * (c s * e (b s).val j) + (e (b s).val j) ^ 2 from fun _ => by ring]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcol j
  rw [Finset.sum_sub_distrib] at hsum_all
  have hones : ∑ _j : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  have hbases : ∑ j : Fin n, ∑ s : Fin r, (e (b s).val j) ^ 2 = (r : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ s : Fin r, ∑ j : Fin n, (e (b s).val j) ^ 2
        = ∑ s : Fin r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hn1 : ‖(b s : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 s
          have hsq : ‖(b s : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j : Fin n, (e (b s).val j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs, e]
          rw [← hsq, hn1, one_pow]
      _ = (r : ℝ) := by simp
  rw [hones, hbases] at hsum_all
  rw [Finset.sum_comm] at hsum_all
  have hrk : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr
  linarith

/-- Elementary trace-Frobenius rank bound: `(tr (Aᵀ B))^2 ≤ k * ‖Aᵀ B‖_F^2`. -/
lemma trace_sq_le_rank_mul_frob_sq {n k : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) :
    let M := Aᵀ * B
    (∑ j : Fin n, M j j) ^ 2 ≤ (k : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  intro M
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.map e.symm.toLinearMap (LinearMap.range M.mulVecLin)
  let b := stdOrthonormalBasis ℝ W
  let r := Module.finrank ℝ W
  have hr : r ≤ k := finrank_range_mulVec_le A B
  let c : Fin n → Fin r → ℝ := fun j s =>
    b.repr ⟨e.symm (M.mulVec (OMA.S_mo_342379_c2.stdBasis j)),
      ⟨M.mulVec (OMA.S_mo_342379_c2.stdBasis j), ⟨OMA.S_mo_342379_c2.stdBasis j, rfl⟩, rfl⟩⟩ s
  have hw_eq : ∀ j i : Fin n, M i j = ∑ s : Fin r, c j s * e (b s).val i := by
    intro j i
    let w : W := ⟨e.symm (M.mulVec (OMA.S_mo_342379_c2.stdBasis j)),
      ⟨M.mulVec (OMA.S_mo_342379_c2.stdBasis j), ⟨OMA.S_mo_342379_c2.stdBasis j, rfl⟩, rfl⟩⟩
    have hval : (w : EuclideanSpace ℝ (Fin n)) = ∑ s : Fin r, c j s • (b s : EuclideanSpace ℝ (Fin n)) := by
      have hrepr : w = ∑ s : Fin r, b.repr w s • b s := (b.sum_repr w).symm
      simpa [c] using congr_arg Subtype.val hrepr
    have hi := congr_arg (fun v => e v i) hval
    have hlhs : e w.val i = M i j := by
      change M.mulVec (OMA.S_mo_342379_c2.stdBasis j) i = M i j
      rw [mulVec_stdBasis]
    rw [hlhs] at hi
    simpa [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hinner_b : ∀ s t : Fin r,
      ∑ i : Fin n, e (b s).val i * e (b t).val i = if s = t then 1 else 0 := by
    intro s t
    have ho : inner ℝ (b s) (b t) = if s = t then 1 else 0 := by
      by_cases hst : s = t
      · subst hst; simp [b.orthonormal.1]
      · simp [hst, b.orthonormal.2 hst]
    have hio : inner ℝ (b s).val (b t).val = ∑ i : Fin n, e (b s).val i * e (b t).val i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, e]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hio, ← Submodule.coe_inner]
    exact ho
  have hfrob : ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = ∑ p : Fin n × Fin r, (c p.1 p.2) ^ 2 := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : Fin n, (M i j) ^ 2
        = ∑ i : Fin n, (∑ s : Fin r, c j s * e (b s).val i) * (∑ t : Fin r, c j t * e (b t).val i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [sq, hw_eq j i]
      _ = ∑ s : Fin r, ∑ t : Fin r, c j s * c j t * (∑ i : Fin n, e (b s).val i * e (b t).val i) := by
          calc _ = ∑ i : Fin n, ∑ s : Fin r, ∑ t : Fin r,
                  c j s * c j t * (e (b s).val i * e (b t).val i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            _ = ∑ s : Fin r, ∑ t : Fin r, ∑ i : Fin n,
                  c j s * c j t * (e (b s).val i * e (b t).val i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
                  (Finset.mul_sum _ _ _).symm
      _ = ∑ s : Fin r, (c j s) ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [hinner_b]
          rw [Finset.sum_eq_single s]
          · simp [sq]
          · intro t _ hts; simp [hts.symm]
          · intro h; exact (h (Finset.mem_univ s)).elim
  have htr : ∑ j : Fin n, M j j = ∑ p : Fin n × Fin r, e (b p.2).val p.1 * c p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_eq j j]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hbasis_sq : ∑ p : Fin n × Fin r, (e (b p.2).val p.1) ^ 2 = (r : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ s : Fin r, ∑ j : Fin n, (e (b s).val j) ^ 2
        = ∑ s : Fin r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hn1 : ‖(b s : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 s
          have hsq : ‖(b s : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j : Fin n, (e (b s).val j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs, e]
          rw [← hsq, hn1, one_pow]
      _ = (r : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin r))
    (fun p => e (b p.2).val p.1) (fun p => c p.1 p.2)
  rw [← htr, hbasis_sq, ← hfrob] at hcs
  have hfrob_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hfrob_nn)

/-! ## Section 2: Walsh-Hadamard matrix and `(1, ∞)` / `(∞, 1)` bounds -/

def hadamardB (t : ℕ) : Matrix (Fin t → Bool) (Fin t → Bool) ℝ :=
  fun x y => (-1 : ℝ) ^ (Finset.univ.filter fun r => x r && y r).card

lemma hadamardB_abs (t : ℕ) (x y : Fin t → Bool) : |hadamardB t x y| = 1 := by
  unfold hadamardB
  simp [abs_pow]

lemma hadamardB_mul_transpose (t : ℕ) :
    hadamardB t * (hadamardB t)ᵀ = ((2 ^ t : ℕ) : ℝ) • (1 : Matrix (Fin t → Bool) (Fin t → Bool) ℝ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hadamardB]
  have hprod : ∀ z : Fin t → Bool,
      (-1 : ℝ) ^ (Finset.univ.filter fun r => x r && z r).card *
        (-1 : ℝ) ^ (Finset.univ.filter fun r => y r && z r).card =
      ∏ r : Fin t, if x r != y r then (if z r then (-1 : ℝ) else 1) else 1 := by
    intro z
    have h1 : ∀ u : Fin t → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter fun r => u r && z r).card =
          ∏ r : Fin t, if u r && z r then (-1 : ℝ) else 1 := by
      intro u
      rw [← Finset.prod_filter]
      simp [Finset.prod_const]
    rw [h1 x, h1 y, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases x r <;> cases y r <;> cases z r <;> norm_num
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (r : Fin t) (b : Bool) =>
    if x r != y r then (if b then (-1 : ℝ) else 1) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const]
  · simp only [hxy, ↓reduceIte, mul_zero]
    have hex : ∃ r : Fin t, x r ≠ y r := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨r, hr⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    cases hx : x r <;> cases hy : y r <;> simp_all

lemma hadamard_frob_bound {t n k : ℕ} (hn : n = 2 ^ t) (A B : Matrix (Fin k) (Fin n) ℝ)
    (ε : ℝ) (_hε : 0 ≤ ε) :
    let e := Fintype.equivOfCardEq (by simp [hn] : Fintype.card (Fin n) = Fintype.card (Fin t → Bool))
    let H : Matrix (Fin n) (Fin n) ℝ := fun i j => hadamardB t (e i) (e j)
    (∀ i j : Fin n,
      |OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (fun r => H r j) -
        OMA.S_mo_342379_c2.dot (A.mulVec (OMA.S_mo_342379_c2.stdBasis i))
          (B.mulVec (fun r => H r j))| ≤ ε) →
    (n : ℝ) * (1 - ε ^ 2) ≤ (k : ℝ) := by
  intro e H happrox
  let M := Aᵀ * B
  let E := (1 : Matrix (Fin n) (Fin n) ℝ) - M
  have hHH : H * Hᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hmul := congr_fun (congr_fun (hadamardB_mul_transpose t) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hmul ⊢
    rw [show (∑ l : Fin n, H i l * H j l) = ∑ l : Fin t → Bool, hadamardB t (e i) l * hadamardB t (e j) l from
      Equiv.sum_comp e (fun l => hadamardB t (e i) l * hadamardB t (e j) l)]
    rw [hmul, show ((2 ^ t : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast hn.symm]
    simp [e.injective.eq_iff]
  have hEH_entry : ∀ i j : Fin n, |(E * H) i j| ≤ ε := by
    intro i j
    have hval : (E * H) i j =
        OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (fun r => H r j) -
        OMA.S_mo_342379_c2.dot (A.mulVec (OMA.S_mo_342379_c2.stdBasis i))
          (B.mulVec (fun r => H r j)) := by
      rw [dot_mulVec_mulVec]
      unfold OMA.S_mo_342379_c2.dot OMA.S_mo_342379_c2.stdBasis
      simp only [E, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mulVec, dotProduct]
      calc ∑ r : Fin n, ((if i = r then 1 else 0) - M i r) * H r j
          = ∑ r : Fin n, (if i = r then 1 else 0) * H r j - ∑ r : Fin n, M i r * H r j := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun r _ => sub_mul _ _ _
        _ = (∑ r : Fin n, (if r = i then 1 else 0) * H r j) -
            ∑ r : Fin n, (if r = i then 1 else 0) * ∑ l : Fin n, (∑ s : Fin k, A s r * B s l) * H l j := by
              congr 1
              · refine Finset.sum_congr rfl fun r _ => ?_
                by_cases h : r = i
                · subst h; simp
                · simp [h, Ne.symm h]
              · symm
                rw [Finset.sum_eq_single i]
                · rw [if_pos rfl, one_mul]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
                · intro r _ hri; rw [if_neg hri, zero_mul]
                · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hval]; exact happrox i j
  have hEH_frob_le : ∑ i : Fin n, ∑ j : Fin n, ((E * H) i j) ^ 2 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ((E * H) i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hEH_entry i j) 2
      _ = (n : ℝ) ^ 2 * ε ^ 2 := by simp [sq, mul_assoc]
  have hEH_frob_eq : ∑ i : Fin n, ∑ j : Fin n, ((E * H) i j) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 := by
    have htr : ∀ (X : Matrix (Fin n) (Fin n) ℝ),
        Matrix.trace (X * Xᵀ) = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
      intro X
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [← htr (E * H), ← htr E]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E H Hᵀ, hHH,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hEH_frob_eq] at hEH_frob_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by rw [hn]; positivity
    exact_mod_cast this
  have hE_frob_le : ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
    nlinarith
  have hEY := eckart_young_rank_bound A B
  simp only [E, M, Matrix.sub_apply] at hE_frob_le hEY ⊢
  linarith

lemma diag_dom_injective {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (hε : ε < 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j| ≤ ε) :
    Function.Injective M.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv0; ext i
    exact ((Finset.eq_empty_iff_forall_notMem.mp hemp) i (Finset.mem_univ i)).elim
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  have hvi_pos : 0 < |v i| := by
    by_contra hle; push Not at hle
    apply hv0; ext j
    have := (hi_max j (Finset.mem_univ j)).trans hle
    exact abs_nonpos_iff.mp this
  have hMv : (M.mulVec v) i = 0 := by
    have := congr_fun (show M.mulVec v = 0 from hv) i
    simpa using this
  have hvi_eq : v i = ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) * v j := by
    have h1 : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j * v j = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    have : ∑ j : Fin n, M i j * v j = 0 := by simpa [Matrix.mulVec, dotProduct] using hMv
    linarith
  have hbound : |v i| ≤ ε * |v i| := by
    calc |v i|
        = |∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) * v j| := by rw [hvi_eq]
      _ ≤ ∑ j : Fin n, |((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j| * |v j| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j| * |v i| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j|) * |v i| :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ε * |v i| := mul_le_mul_of_nonneg_right (hrow i) hvi_pos.le
  nlinarith

/-! ## Section 3: Part 4 duality bound for `1 < p, q < ∞` -/

lemma lpNorm_nonneg {n : ℕ} (p : ℝ) (u : Fin n → ℝ) : 0 ≤ OMA.S_mo_342379_c2.lpNorm p u := by
  unfold OMA.S_mo_342379_c2.lpNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma part4_duality {n k : ℕ} {p q ε : ℝ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : ∀ y x : Fin n → ℝ,
      |OMA.S_mo_342379_c2.dot y x - OMA.S_mo_342379_c2.dot (A.mulVec y) (B.mulVec x)| ≤
        ε * OMA.S_mo_342379_c2.lpNorm p y * OMA.S_mo_342379_c2.lpNorm q x) :
    n ≤ k := by
  by_contra hlt
  push Not at hlt
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hbot
    have hr := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hbot, finrank_bot, add_zero] at hr
    have hle : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ k := by
      simpa using Submodule.finrank_le (LinearMap.range B.mulVecLin)
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let y : Fin n → ℝ := fun i => if 0 ≤ v i then |v i| ^ (q - 1) else -(|v i| ^ (q - 1))
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hqp : (q - 1) * p = q := by
    have : (1 / p + 1 / q) * (p * q) = p * q := by rw [hpq, one_mul]
    field_simp [hp_pos.ne', hq_pos.ne'] at this
    linarith
  have hdot_yv : OMA.S_mo_342379_c2.dot y v = ∑ i : Fin n, |v i| ^ q := by
    unfold OMA.S_mo_342379_c2.dot
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]
    by_cases hvi : 0 ≤ v i
    · simp only [hvi, ↓reduceIte]
      rw [abs_of_nonneg hvi]
      calc (v i) ^ (q - 1) * v i
          = (v i) ^ (q - 1) * (v i) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (v i) ^ ((q - 1) + 1) := by
            by_cases h0 : v i = 0
            · simp [h0, Real.zero_rpow (by linarith : q ≠ 0)]
            · exact (Real.rpow_add (lt_of_le_of_ne hvi (Ne.symm h0)) _ _).symm
        _ = (v i) ^ q := by ring_nf
    · simp only [hvi, ↓reduceIte]
      push Not at hvi
      have habs : |v i| = -v i := abs_of_neg hvi
      have hpos : 0 < -v i := by linarith
      calc -(|v i| ^ (q - 1)) * v i
          = (-v i) ^ (q - 1) * (-v i) := by rw [habs]; ring
        _ = (-v i) ^ (q - 1) * (-v i) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (-v i) ^ ((q - 1) + 1) := (Real.rpow_add hpos _ _).symm
        _ = |v i| ^ q := by rw [habs]; ring_nf
  have hnorm_y : OMA.S_mo_342379_c2.lpNorm p y = (∑ i : Fin n, |v i| ^ q) ^ (1 / p) := by
    unfold OMA.S_mo_342379_c2.lpNorm
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]
    have habs : |if 0 ≤ v i then |v i| ^ (q - 1) else -(|v i| ^ (q - 1))| = |v i| ^ (q - 1) := by
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [habs, ← Real.rpow_mul (abs_nonneg _), hqp]
  have hS_pos : 0 < ∑ i : Fin n, |v i| ^ q := by
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (abs_pos.mpr hi) q⟩
  have hprod : OMA.S_mo_342379_c2.lpNorm p y * OMA.S_mo_342379_c2.lpNorm q v =
      ∑ i : Fin n, |v i| ^ q := by
    rw [hnorm_y]
    unfold OMA.S_mo_342379_c2.lpNorm
    rw [← Real.rpow_add hS_pos, hpq, Real.rpow_one]
  have hBv : B.mulVec v = 0 := hv_ker
  have hbd := happrox y v
  rw [hBv, show OMA.S_mo_342379_c2.dot (A.mulVec y) 0 = 0 by simp [OMA.S_mo_342379_c2.dot],
      sub_zero, hdot_yv, abs_of_pos hS_pos, mul_assoc, hprod] at hbd
  nlinarith

/-! ## Section 4: Part 5 Gaussian Johnson-Lindenstrauss upper bound at `p = 2` -/

lemma lpNorm_two_eq_sqrt_dot {n : ℕ} (u : Fin n → ℝ) :
    OMA.S_mo_342379_c2.lpNorm 2 u = Real.sqrt (OMA.S_mo_342379_c2.dot u u) := by
  unfold OMA.S_mo_342379_c2.lpNorm OMA.S_mo_342379_c2.dot
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]

lemma sq_lpNorm_two {n : ℕ} (u : Fin n → ℝ) :
    (OMA.S_mo_342379_c2.lpNorm 2 u) ^ 2 = OMA.S_mo_342379_c2.dot u u := by
  rw [lpNorm_two_eq_sqrt_dot, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma gaussian_1d_mgf (t : ℝ) (ht : t < 1 / 2) :
    ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) =
      (Real.sqrt (1 - 2 * t))⁻¹ := by
  rw [integral_const_mul, integral_gaussian (1 / 2 - t)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h12t : 0 < 1 - 2 * t := by linarith
  have hpos : 0 < 1 / 2 - t := by linarith
  rw [show Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) by field_simp,
      Real.sqrt_div (by positivity), ← mul_div_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_div]

lemma gaussian_1d_prob_one :
    ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
  simpa using gaussian_1d_mgf 0 (by norm_num)

noncomputable def stdGaussN (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2))

lemma lintegral_stdGaussN_exp_sq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (t : ℝ) (ht : t < 1 / 2) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp (t * (inner ℝ w x) ^ 2)) ∂(stdGaussN n) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * t))⁻¹) := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : w = 0 := Subsingleton.elim w 0
    simp [this] at hw
  let i0 : Fin n := ⟨0, hn_pos⟩
  let v0 : Fin n → EuclideanSpace ℝ (Fin n) := fun _ => w
  let s0 : Set (Fin n) := {i0}
  have horth_sing : Orthonormal ℝ (s0.domRestrict v0) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hx : x.1 = i0 := Set.mem_singleton_iff.mp x.2
    have hy : y.1 = i0 := Set.mem_singleton_iff.mp y.2
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    simp [Set.domRestrict, v0, hw]
  obtain ⟨b, hb⟩ := horth_sing.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  let j0 : Fin n := i0
  have hj0 : b j0 = w := hb i0 (Set.mem_singleton i0)
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  have hUj0 : ∀ x : EuclideanSpace ℝ (Fin n), U x j0 = inner ℝ w x := by
    intro x
    change b.repr x j0 = inner ℝ w x
    rw [OrthonormalBasis.repr_apply_apply, hj0]
  have hnorm_U : ∀ x : EuclideanSpace ℝ (Fin n), ‖U x‖ = ‖x‖ := U.norm_map
  have hdens_meas : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2)) := by
    fun_prop
  unfold stdGaussN
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas (by fun_prop)]
  simp only [Pi.mul_apply]
  simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp _)]
  have hU_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (t * (inner ℝ w x) ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖U x‖ ^ 2 / 2) * Real.exp (t * (U x j0) ^ 2) := by
    intro x; rw [hnorm_U x, hUj0 x]
  simp_rw [hU_eq]
  rw [U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (t * (z j0) ^ 2)))]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he_mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have he_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (t * (z j0) ^ 2) =
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(if i = j0 then (1 / 2 - t) else 1 / 2) * (e z i) ^ 2) := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ∑ i : Fin n, ‖z i‖ ^ 2 = ∑ i : Fin n, (e z i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖z.ofLp i‖ ^ 2 = (z.ofLp i) ^ 2
      simp [Real.norm_eq_abs]
    rw [hnorm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
        mul_assoc, ← Real.exp_add]
    congr 2
    have hsum : ∑ i : Fin n, -(if i = j0 then 1 / 2 - t else 1 / 2) * (e z i) ^ 2 =
        -(∑ i : Fin n, (e z i) ^ 2) / 2 + t * (e z j0) ^ 2 := by
      have : ∀ i : Fin n, -(if i = j0 then 1 / 2 - t else 1 / 2) * (e z i) ^ 2 =
          -(e z i) ^ 2 / 2 + if i = j0 then t * (e z i) ^ 2 else 0 := by
        intro i; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum]
    rfl
  simp_rw [he_eq]
  rw [he_mp.lintegral_comp_emb e.measurableEmbedding
    (fun y : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(if i = j0 then (1 / 2 - t) else 1 / 2) * (y i) ^ 2)))]
  have hprod_ofReal : ∀ y : Fin n → ℝ,
      ENNReal.ofReal (∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(if i = j0 then (1 / 2 - t) else 1 / 2) * (y i) ^ 2)) =
      ∏ i : Fin n, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(if i = j0 then (1 / 2 - t) else 1 / 2) * (y i) ^ 2)) := fun y =>
    ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity
  simp_rw [hprod_ofReal]
  let f : Fin n → ℝ → ℝ := fun i s =>
    (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(if i = j0 then 1 / 2 - t else 1 / 2) * s ^ 2)
  have hf_int : ∀ i : Fin n, Integrable (f i) volume := by
    intro i
    dsimp only [f]
    refine (integrable_exp_neg_mul_sq ?_).const_mul _
    split_ifs <;> linarith
  have hf_nn : ∀ i : Fin n, ∀ s, 0 ≤ f i s := fun i s => by dsimp only [f]; positivity
  have hprod_fin : ∫⁻ y : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal (f i (y i)) ∂volume =
      ∏ i : Fin n, ∫⁻ s : ℝ, ENNReal.ofReal (f i s) ∂volume := by
    have hlint : ∀ (m : ℕ) (g : Fin m → ℝ → ℝ≥0∞),
        (∀ i, Measurable (g i)) →
        ∫⁻ y : Fin m → ℝ, ∏ i : Fin m, g i (y i) ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
          ∏ i : Fin m, ∫⁻ s : ℝ, g i s ∂volume := by
      intro m
      induction m with
      | zero => intro g _; simp
      | succ m ih =>
        intro g hg
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
        rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurableEmbedding]
        have hsplit : ∀ p : ℝ × (Fin m → ℝ),
            ∏ i : Fin (m + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i) =
            g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
          intro p; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove]
        simp_rw [hsplit]
        have hfg : Measurable (fun p : ℝ × (Fin m → ℝ) => g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j)) :=
          ((hg 0).comp measurable_fst).mul
            (Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
        rw [lintegral_prod _ hfg.aemeasurable]
        have hstep : ∀ x : ℝ,
            ∫⁻ y : Fin m → ℝ, g 0 x * ∏ j : Fin m, g j.succ (y j)
              ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
            g 0 x * ∏ j : Fin m, ∫⁻ s : ℝ, g j.succ s ∂volume := by
          intro x
          have hpm : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, g j.succ (y j)) :=
            Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
          rw [lintegral_const_mul _ hpm, ih (fun j => g j.succ) (fun j => hg j.succ)]
        simp_rw [hstep]
        rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
    exact hlint n (fun i s => ENNReal.ofReal (f i s)) (fun i => by dsimp only [f]; fun_prop)
  rw [hprod_fin]
  have hval_i : ∀ i : Fin n, ∫⁻ s : ℝ, ENNReal.ofReal (f i s) ∂volume =
      ENNReal.ofReal (if i = j0 then (Real.sqrt (1 - 2 * t))⁻¹ else 1) := by
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int i) (Filter.Eventually.of_forall (hf_nn i))]
    congr 1
    by_cases hi : i = j0
    · subst hi; simp only [f, ↓reduceIte]; exact gaussian_1d_mgf t ht
    · simp only [f, hi, ↓reduceIte]
      convert gaussian_1d_prob_one using 2 with x
  calc ∏ i : Fin n, ∫⁻ s : ℝ, ENNReal.ofReal (f i s) ∂volume
      = ∏ i : Fin n, ENNReal.ofReal (if i = j0 then (Real.sqrt (1 - 2 * t))⁻¹ else 1) :=
        Finset.prod_congr rfl fun i _ => hval_i i
    _ = ENNReal.ofReal ((Real.sqrt (1 - 2 * t))⁻¹) := by
        rw [Finset.prod_eq_single j0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j0)).elim

lemma stdGaussN_isProbability {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (stdGaussN n) := by
  refine ⟨?_⟩
  let w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hw : ‖w‖ = 1 := by simp [w]
  have h := lintegral_stdGaussN_exp_sq w hw 0 (by norm_num)
  simpa using h

lemma log_one_add_le (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (1 + δ) ≤ δ - δ ^ 2 / 4 := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 4 - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (x * (1 - x) / (2 * (1 + x))) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 4) (1 - x / 2) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      (((hasDerivAt_id x).const_add 1).log h1x).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by field_simp [h1x]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc 0 1 := interior_subset hx
      rw [(hderiv x hxm).deriv]
      exact div_nonneg (mul_nonneg hxm.1 (by linarith [hxm.2])) (by linarith [hxm.1])
  have h0 : f 0 ≤ f δ := hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

lemma log_one_sub_le (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Real.log (1 - δ) ≤ -δ - δ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => -x - x ^ 2 / 2 - Real.log (1 - x)
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (x ^ 2 / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => -x - x ^ 2 / 2) (-1 - x) x :=
      ((hasDerivAt_id x).neg.sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by field_simp [h1x]; ring)
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Ico 0 1 := interior_subset hx
      rw [(hderiv x hxm).deriv]
      exact div_nonneg (sq_nonneg x) (by linarith [hxm.2])
  have h0 : f 0 ≤ f δ := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [f, neg_zero, sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

lemma jl_tail_bound {n k : ℕ} (hn : 1 ≤ n) (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ := Measure.pi (fun _ : Fin k => stdGaussN n)
    μ {A | ε < |((k : ℝ)⁻¹ * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2) - 1|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := by
  intro μ
  have : IsProbabilityMeasure (stdGaussN n) := stdGaussN_isProbability hn
  have : SigmaFinite (stdGaussN n) := inferInstance
  have hmgf : ∀ t : ℝ, t < 1 / 2 →
      ∫⁻ A : Fin k → EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2)) ∂μ =
      ENNReal.ofReal (((Real.sqrt (1 - 2 * t))⁻¹) ^ k) := by
    intro t ht
    have hprod_eq : ∀ A : Fin k → EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2)) =
        ∏ r : Fin k, ENNReal.ofReal (Real.exp (t * (inner ℝ w (A r)) ^ 2)) := by
      intro A
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
          Finset.mul_sum]
    simp_rw [hprod_eq]
    have hpi : ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable g →
        ∫⁻ A : Fin m → EuclideanSpace ℝ (Fin n), ∏ r : Fin m, g (A r)
          ∂(Measure.pi fun _ : Fin m => stdGaussN n) =
        (∫⁻ x : EuclideanSpace ℝ (Fin n), g x ∂(stdGaussN n)) ^ m := by
      intro m g hg
      induction m with
      | zero => simp
      | succ m ih =>
        have hmp := measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => stdGaussN n) 0
        rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
        have hsplit : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)),
            ∏ r : Fin (m + 1), g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => EuclideanSpace ℝ (Fin n)) 0).symm p r) =
            g p.1 * ∏ j : Fin m, g (p.2 j) := by
          intro p; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove]
        simp_rw [hsplit]
        have hfg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) =>
            g p.1 * ∏ j : Fin m, g (p.2 j)) :=
          (hg.comp measurable_fst).mul
            (Finset.measurable_prod Finset.univ fun j _ => hg.comp ((measurable_pi_apply j).comp measurable_snd))
        rw [lintegral_prod _ hfg.aemeasurable]
        have hstep : ∀ x : EuclideanSpace ℝ (Fin n),
            ∫⁻ y : Fin m → EuclideanSpace ℝ (Fin n), g x * ∏ j : Fin m, g (y j)
              ∂(Measure.pi fun _ : Fin m => stdGaussN n) =
            g x * (∫⁻ z : EuclideanSpace ℝ (Fin n), g z ∂stdGaussN n) ^ m := by
          intro x
          have hpm : Measurable (fun y : Fin m → EuclideanSpace ℝ (Fin n) => ∏ j : Fin m, g (y j)) :=
            Finset.measurable_prod Finset.univ fun j _ => hg.comp (measurable_pi_apply j)
          rw [lintegral_const_mul _ hpm, ih]
        simp_rw [hstep]
        rw [lintegral_mul_const _ hg, pow_succ']
    have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (t * (inner ℝ w x) ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ((measurable_const.inner measurable_id).pow_const 2)))
    dsimp only [μ]
    rw [hpi k _ hg_meas, lintegral_stdGaussN_exp_sq w hw t ht,
        ← ENNReal.ofReal_pow (by positivity)]
  have hupper : μ {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := by
    let t : ℝ := ε / (2 * (1 + ε))
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_lt : t < 1 / 2 := by
      dsimp only [t]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsub : {A : Fin k → EuclideanSpace ℝ (Fin n) | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ⊆
        {A | ENNReal.ofReal (Real.exp (t * ((1 + ε) * (k : ℝ)))) ≤
          ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2))} := by
      intro A hA
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt hA) ht_pos.le))
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun A => ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2)))
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun r _ => (measurable_const.inner (measurable_pi_apply r)).pow_const 2)))).aemeasurable) (ENNReal.ofReal (Real.exp (t * ((1 + ε) * (k : ℝ)))))
    rw [hmgf t ht_lt] at hmark
    have hle1 : ENNReal.ofReal (Real.exp (t * ((1 + ε) * (k : ℝ)))) *
        μ {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ≤
        ENNReal.ofReal (((Real.sqrt (1 - 2 * t))⁻¹) ^ k) :=
      (mul_le_mul_right (measure_mono hsub) _).trans hmark
    have hc_pos : 0 < Real.exp (t * ((1 + ε) * (k : ℝ))) := Real.exp_pos _
    have hle2 : μ {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(t * ((1 + ε) * (k : ℝ)))) * ((Real.sqrt (1 - 2 * t))⁻¹) ^ k) := by
      calc _ = ENNReal.ofReal (Real.exp (-(t * ((1 + ε) * (k : ℝ))))) *
              (ENNReal.ofReal (Real.exp (t * ((1 + ε) * (k : ℝ)))) *
                μ {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * ((1 + ε) * (k : ℝ))))) *
              ENNReal.ofReal (((Real.sqrt (1 - 2 * t))⁻¹) ^ k) := mul_le_mul_right hle1 _
        _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    refine hle2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h12t : 1 - 2 * t = (1 + ε)⁻¹ := by dsimp only [t]; field_simp; ring
    have hsqrt_inv : (Real.sqrt (1 - 2 * t))⁻¹ = Real.exp ((1 / 2) * Real.log (1 + ε)) := by
      rw [h12t, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (by linarith : 0 < 1 + ε)]
      ring_nf
    rw [hsqrt_inv, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog := log_one_add_le ε hε0.le hε1.le
    have htk : -(t * ((1 + ε) * (k : ℝ))) = -(k : ℝ) * ε / 2 := by
      dsimp only [t]; field_simp
    rw [htk]
    nlinarith
  have hlower : μ {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := by
    let t : ℝ := -ε / (2 * (1 - ε))
    have ht_neg : t < 0 := by
      dsimp only [t]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have ht_lt : t < 1 / 2 := by linarith
    have hsub : {A : Fin k → EuclideanSpace ℝ (Fin n) | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} ⊆
        {A | ENNReal.ofReal (Real.exp (t * ((1 - ε) * (k : ℝ)))) ≤
          ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2))} := by
      intro A hA
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt hA) ht_neg.le))
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun A => ENNReal.ofReal (Real.exp (t * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2)))
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun r _ => (measurable_const.inner (measurable_pi_apply r)).pow_const 2)))).aemeasurable) (ENNReal.ofReal (Real.exp (t * ((1 - ε) * (k : ℝ)))))
    rw [hmgf t ht_lt] at hmark
    have hle1 : ENNReal.ofReal (Real.exp (t * ((1 - ε) * (k : ℝ)))) *
        μ {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} ≤
        ENNReal.ofReal (((Real.sqrt (1 - 2 * t))⁻¹) ^ k) :=
      (mul_le_mul_right (measure_mono hsub) _).trans hmark
    have hle2 : μ {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(t * ((1 - ε) * (k : ℝ)))) * ((Real.sqrt (1 - 2 * t))⁻¹) ^ k) := by
      calc _ = ENNReal.ofReal (Real.exp (-(t * ((1 - ε) * (k : ℝ))))) *
              (ENNReal.ofReal (Real.exp (t * ((1 - ε) * (k : ℝ)))) *
                μ {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * ((1 - ε) * (k : ℝ))))) *
              ENNReal.ofReal (((Real.sqrt (1 - 2 * t))⁻¹) ^ k) := mul_le_mul_right hle1 _
        _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    refine hle2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1e : 1 - ε ≠ 0 := by linarith
    have h12t : 1 - 2 * t = (1 - ε)⁻¹ := by dsimp only [t]; field_simp [h1e]; ring
    have hsqrt_inv : (Real.sqrt (1 - 2 * t))⁻¹ = Real.exp ((1 / 2) * Real.log (1 - ε)) := by
      rw [h12t, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (by linarith : 0 < 1 - ε)]
      ring_nf
    rw [hsqrt_inv, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog := log_one_sub_le ε hε0.le hε1
    have htk : -(t * ((1 - ε) * (k : ℝ))) = (k : ℝ) * ε / 2 := by
      dsimp only [t]; field_simp [h1e]
    rw [htk]
    nlinarith
  have hk_cases : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
  rcases hk_cases with rfl | hk_pos
  · calc μ {A | ε < |((0 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 0, (inner ℝ w (A r)) ^ 2 - 1|}
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((0 : ℕ) : ℝ) * ε ^ 2 / 8)) := by
          rw [show (2 : ℝ) * Real.exp (-((0 : ℕ) : ℝ) * ε ^ 2 / 8) = 2 by norm_num]
          exact_mod_cast (by norm_num : (1 : ℝ) ≤ 2)
  · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hsub_u : {A : Fin k → EuclideanSpace ℝ (Fin n) |
        ε < |((k : ℝ)⁻¹ * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2) - 1|} ⊆
        {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ∪
        {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} := by
      intro A hA
      rw [Set.mem_ofPred_eq, lt_abs] at hA
      rcases hA with h1 | h2
      · left; rw [Set.mem_ofPred_eq]
        have := (mul_lt_mul_iff_right₀ hkR).mpr h1
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hkR.ne', one_mul, mul_one] at this
        linarith
      · right; rw [Set.mem_ofPred_eq]
        have := (mul_lt_mul_iff_right₀ hkR).mpr h2
        rw [mul_neg, mul_sub, ← mul_assoc, mul_inv_cancel₀ hkR.ne', one_mul, mul_one] at this
        linarith
    calc μ {A | ε < |((k : ℝ)⁻¹ * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2) - 1|}
        ≤ μ ({A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} ∪
            {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)}) := measure_mono hsub_u
      _ ≤ μ {A | (1 + ε) * (k : ℝ) < ∑ r : Fin k, (inner ℝ w (A r)) ^ 2} +
          μ {A | ∑ r : Fin k, (inner ℝ w (A r)) ^ 2 < (1 - ε) * (k : ℝ)} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * ε ^ 2 / 8)) +
          ENNReal.ofReal (Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := add_le_add hupper hlower
      _ = ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

lemma part5_jl {n m : ℕ} (y x : Fin m → Fin n → ℝ) (ε : ℝ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ),
      k ≤ Nat.floor (8 * Real.log (4 * (m : ℝ) ^ 2) / ε ^ 2) + 1 ∧
      ∀ i j : Fin m,
        |OMA.S_mo_342379_c2.dot (y i) (x j) -
          OMA.S_mo_342379_c2.dot (A.mulVec (y i)) (A.mulVec (x j))| ≤
          ε * OMA.S_mo_342379_c2.lpNorm 2 (y i) * OMA.S_mo_342379_c2.lpNorm 2 (x j) := by
  let k : ℕ := Nat.floor (8 * Real.log (4 * (m : ℝ) ^ 2) / ε ^ 2) + 1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h4m2_pos : 0 < 4 * (m : ℝ) ^ 2 := by positivity
  have hlog_pos : 0 < Real.log (4 * (m : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hk_gt : 8 * Real.log (4 * (m : ℝ) ^ 2) / ε ^ 2 < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (8 * Real.log (4 * (m : ℝ) ^ 2) / ε ^ 2)
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let unitOf : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun v =>
    if OMA.S_mo_342379_c2.lpNorm 2 v = 0 then 0 else (OMA.S_mo_342379_c2.lpNorm 2 v)⁻¹ • e.symm v
  have hnorm_e : ∀ v : Fin n → ℝ, ‖e.symm v‖ = OMA.S_mo_342379_c2.lpNorm 2 v := by
    intro v
    rw [lpNorm_two_eq_sqrt_dot, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq, e]
  have hnorm_unit : ∀ v : Fin n → ℝ, OMA.S_mo_342379_c2.lpNorm 2 v ≠ 0 → ‖unitOf v‖ = 1 := by
    intro v hv
    simp only [unitOf, hv, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (lpNorm_nonneg 2 v) (Ne.symm hv))),
      hnorm_e v, inv_mul_cancel₀ hv]
  let pairVecs : Fin m × Fin m → Finset (EuclideanSpace ℝ (Fin n)) := fun p =>
    let u := unitOf (y p.1)
    let v := unitOf (x p.2)
    (if ‖u + v‖ = 0 then ∅ else {‖u + v‖⁻¹ • (u + v)}) ∪
    (if ‖u - v‖ = 0 then ∅ else {‖u - v‖⁻¹ • (u - v)})
  let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.biUnion pairVecs
  have hS_unit : ∀ w ∈ S, ‖w‖ = 1 := by
    intro w hw
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hw
    simp only [pairVecs, Finset.mem_union] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 with hz
      · simp at h1
      · rw [Finset.mem_singleton.mp h1, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))),
            inv_mul_cancel₀ hz]
    · split_ifs at h2 with hz
      · simp at h2
      · rw [Finset.mem_singleton.mp h2, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))),
            inv_mul_cancel₀ hz]
  have hS_card : S.card ≤ 2 * m ^ 2 := by
    calc S.card
        ≤ ∑ p : Fin m × Fin m, (pairVecs p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin m × Fin m, 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          dsimp only [pairVecs]
          refine (Finset.card_union_le _ _).trans ?_
          have hc1 : (if ‖unitOf (y p.1) + unitOf (x p.2)‖ = 0 then (∅ : Finset (EuclideanSpace ℝ (Fin n))) else {‖unitOf (y p.1) + unitOf (x p.2)‖⁻¹ • (unitOf (y p.1) + unitOf (x p.2))}).card ≤ 1 := by
            split_ifs <;> simp
          have hc2 : (if ‖unitOf (y p.1) - unitOf (x p.2)‖ = 0 then (∅ : Finset (EuclideanSpace ℝ (Fin n))) else {‖unitOf (y p.1) - unitOf (x p.2)‖⁻¹ • (unitOf (y p.1) - unitOf (x p.2))}).card ≤ 1 := by
            split_ifs <;> simp
          omega
      _ = 2 * m ^ 2 := by simp [sq, mul_comm]
  let μ := Measure.pi (fun _ : Fin k => stdGaussN n)
  have : IsProbabilityMeasure (stdGaussN n) := stdGaussN_isProbability hn
  let bad : EuclideanSpace ℝ (Fin n) → Set (Fin k → EuclideanSpace ℝ (Fin n)) := fun w =>
    {A | ε < |((k : ℝ)⁻¹ * ∑ r : Fin k, (inner ℝ w (A r)) ^ 2) - 1|}
  have hbad_lt : μ (⋃ w ∈ S, bad w) < 1 := by
    have hsum_le : μ (⋃ w ∈ S, bad w) ≤
        ∑ w ∈ S, ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) :=
      (measure_biUnion_finset_le S bad).trans
        (Finset.sum_le_sum fun w hw => jl_tail_bound hn w (hS_unit w hw) ε hε0 hε1)
    have hreal : (S.card : ℝ) * (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) < 1 := by
      have hcardR : (S.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by exact_mod_cast hS_card
      have hexp_lt : Real.exp (-(k : ℝ) * ε ^ 2 / 8) < (4 * (m : ℝ) ^ 2)⁻¹ := by
        rw [show (4 * (m : ℝ) ^ 2)⁻¹ = Real.exp (-Real.log (4 * (m : ℝ) ^ 2)) by rw [Real.exp_neg, Real.exp_log h4m2_pos]]
        apply Real.exp_lt_exp.mpr
        have : 8 * Real.log (4 * (m : ℝ) ^ 2) < (k : ℝ) * ε ^ 2 := by
          exact (div_lt_iff₀ (pow_pos hε0 2)).mp hk_gt
        linarith
      calc (S.card : ℝ) * (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8))
          ≤ (2 * (m : ℝ) ^ 2) * (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = (4 * (m : ℝ) ^ 2) * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by ring
        _ < (4 * (m : ℝ) ^ 2) * (4 * (m : ℝ) ^ 2)⁻¹ :=
            mul_lt_mul_of_pos_left hexp_lt h4m2_pos
        _ = 1 := mul_inv_cancel₀ h4m2_pos.ne'
    calc μ (⋃ w ∈ S, bad w)
        ≤ ∑ _w ∈ S, ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := hsum_le
      _ = ENNReal.ofReal ((S.card : ℝ) * (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hreal
      _ = 1 := ENNReal.ofReal_one
  have hex_good : ∃ A : Fin k → EuclideanSpace ℝ (Fin n), ∀ w ∈ S, A ∉ bad w := by
    by_contra hall; push Not at hall
    have huniv : (⋃ w ∈ S, bad w) = Set.univ := by
      ext A; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; obtain ⟨w, hw, hbw⟩ := hall A; exact ⟨w, hw, hbw⟩
    rw [huniv, measure_univ] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨Araw, hAraw⟩ := hex_good
  let Amat : Matrix (Fin k) (Fin n) ℝ := fun r i => (Real.sqrt (k : ℝ))⁻¹ * e (Araw r) i
  refine ⟨k, Amat, le_rfl, fun i j => ?_⟩
  have hnorm_map : ∀ z : EuclideanSpace ℝ (Fin n),
      OMA.S_mo_342379_c2.dot (Amat.mulVec (e z)) (Amat.mulVec (e z)) =
        (k : ℝ)⁻¹ * ∑ r : Fin k, (inner ℝ z (Araw r)) ^ 2 := by
    intro z
    unfold OMA.S_mo_342379_c2.dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : Amat.mulVec (e z) r = (Real.sqrt (k : ℝ))⁻¹ * inner ℝ z (Araw r) := by
      simp only [Matrix.mulVec, dotProduct, Amat]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by
        change (Real.sqrt (k : ℝ))⁻¹ * (Araw r).ofLp x * z.ofLp x = (Real.sqrt (k : ℝ))⁻¹ * ((Araw r).ofLp x * z.ofLp x)
        ring
    rw [hmul, ← sq, mul_pow, inv_pow, Real.sq_sqrt hkR.le]
  have hS_dist : ∀ z : EuclideanSpace ℝ (Fin n),
      (z = 0 ∨ (‖z‖⁻¹ • z) ∈ S) →
      |OMA.S_mo_342379_c2.dot (Amat.mulVec (e z)) (Amat.mulVec (e z)) - ‖z‖ ^ 2| ≤ ε * ‖z‖ ^ 2 := by
    intro z hz
    rcases hz with rfl | hmem
    · simp [OMA.S_mo_342379_c2.dot]
    · by_cases hz0 : ‖z‖ = 0
      · have : z = 0 := norm_eq_zero.mp hz0
        subst this; simp [OMA.S_mo_342379_c2.dot]
      · have hnot := hAraw (‖z‖⁻¹ • z) hmem
        simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
        have hscale : OMA.S_mo_342379_c2.dot (Amat.mulVec (e (‖z‖⁻¹ • z))) (Amat.mulVec (e (‖z‖⁻¹ • z))) =
            (‖z‖ ^ 2)⁻¹ * OMA.S_mo_342379_c2.dot (Amat.mulVec (e z)) (Amat.mulVec (e z)) := by
          rw [hnorm_map, hnorm_map]
          have : ∀ r : Fin k, (inner ℝ (‖z‖⁻¹ • z) (Araw r)) ^ 2 =
              (‖z‖ ^ 2)⁻¹ * (inner ℝ z (Araw r)) ^ 2 := by
            intro r; rw [inner_smul_left, RCLike.conj_to_real, mul_pow, inv_pow]
          simp_rw [this, ← Finset.mul_sum]; ring
        rw [← hnorm_map (‖z‖⁻¹ • z), hscale] at hnot
        have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz0
        have := mul_le_mul_of_nonneg_right hnot hz2.le
        rw [← abs_of_pos hz2, ← abs_mul, sub_mul, one_mul, abs_of_pos hz2,
            show (‖z‖ ^ 2)⁻¹ * OMA.S_mo_342379_c2.dot (Amat.mulVec (e z)) (Amat.mulVec (e z)) * ‖z‖ ^ 2 = OMA.S_mo_342379_c2.dot (Amat.mulVec (e z)) (Amat.mulVec (e z)) by field_simp [hz2.ne']] at this
        exact this
  by_cases hy0 : OMA.S_mo_342379_c2.lpNorm 2 (y i) = 0
  · have hyz : y i = 0 := by
      have := hnorm_e (y i); rw [hy0] at this
      exact e.symm.injective (by simpa using norm_eq_zero.mp this)
    simp [hyz, OMA.S_mo_342379_c2.dot, OMA.S_mo_342379_c2.lpNorm]
  by_cases hx0 : OMA.S_mo_342379_c2.lpNorm 2 (x j) = 0
  · have hxz : x j = 0 := by
      have := hnorm_e (x j); rw [hx0] at this
      exact e.symm.injective (by simpa using norm_eq_zero.mp this)
    simp [hxz, OMA.S_mo_342379_c2.dot, OMA.S_mo_342379_c2.lpNorm]
  let u := unitOf (y i)
  let v := unitOf (x j)
  have hu_norm : ‖u‖ = 1 := hnorm_unit (y i) hy0
  have hv_norm : ‖v‖ = 1 := hnorm_unit (x j) hx0
  have hadd_mem : u + v = 0 ∨ (‖u + v‖⁻¹ • (u + v)) ∈ S := by
    by_cases h0 : ‖u + v‖ = 0
    · exact Or.inl (norm_eq_zero.mp h0)
    · right
      have hne : u + v ≠ 0 := fun h => h0 (by simp [h])
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      simp [pairVecs, u, v, hne]
  have hsub_mem : u - v = 0 ∨ (‖u - v‖⁻¹ • (u - v)) ∈ S := by
    by_cases h0 : ‖u - v‖ = 0
    · exact Or.inl (norm_eq_zero.mp h0)
    · right
      have hne : u - v ≠ 0 := fun h => h0 (by simp [h])
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      simp [pairVecs, u, v, hne]
  have h1 := hS_dist (u + v) hadd_mem
  have h2 := hS_dist (u - v) hsub_mem
  have hpol_id : OMA.S_mo_342379_c2.dot (e u) (e v) = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := by
    have hpar1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
    have hpar2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hi : inner ℝ u v = OMA.S_mo_342379_c2.dot (e u) (e v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [OMA.S_mo_342379_c2.dot, dotProduct, mul_comm, e]
    linarith
  have hpol_A : OMA.S_mo_342379_c2.dot (Amat.mulVec (e u)) (Amat.mulVec (e v)) =
      (OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u + v))) (Amat.mulVec (e (u + v))) -
       OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u - v))) (Amat.mulVec (e (u - v)))) / 4 := by
    rw [map_add, map_sub, Matrix.mulVec_add, Matrix.mulVec_sub]
    unfold OMA.S_mo_342379_c2.dot
    simp only [Pi.add_apply, Pi.sub_apply]
    have : ∀ r : Fin k,
        (Amat.mulVec (e u) r + Amat.mulVec (e v) r) * (Amat.mulVec (e u) r + Amat.mulVec (e v) r) -
        (Amat.mulVec (e u) r - Amat.mulVec (e v) r) * (Amat.mulVec (e u) r - Amat.mulVec (e v) r) =
        4 * (Amat.mulVec (e u) r * Amat.mulVec (e v) r) := fun r => by ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [this, ← Finset.mul_sum]
    ring
  have hpar_sum : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have hpar := parallelogram_law_with_norm ℝ u v
    rw [hu_norm, hv_norm] at hpar
    nlinarith
  have hunit_bd : |OMA.S_mo_342379_c2.dot (e u) (e v) -
      OMA.S_mo_342379_c2.dot (Amat.mulVec (e u)) (Amat.mulVec (e v))| ≤ ε := by
    rw [hpol_id, hpol_A]
    set a := OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u + v))) (Amat.mulVec (e (u + v))) - ‖u + v‖ ^ 2
    set b := OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u - v))) (Amat.mulVec (e (u - v))) - ‖u - v‖ ^ 2
    rw [show (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 -
        (OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u + v))) (Amat.mulVec (e (u + v))) -
         OMA.S_mo_342379_c2.dot (Amat.mulVec (e (u - v))) (Amat.mulVec (e (u - v)))) / 4 =
        (b - a) / 4 by dsimp only [a, b]; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hab : |b - a| ≤ |b| + |a| := abs_sub b a
    have hsum4 : ε * ‖u + v‖ ^ 2 + ε * ‖u - v‖ ^ 2 = 4 * ε := by rw [← mul_add, hpar_sum]; ring
    linarith
  have hy_pos : 0 < OMA.S_mo_342379_c2.lpNorm 2 (y i) := lt_of_le_of_ne (lpNorm_nonneg 2 _) (Ne.symm hy0)
  have hx_pos : 0 < OMA.S_mo_342379_c2.lpNorm 2 (x j) := lt_of_le_of_ne (lpNorm_nonneg 2 _) (Ne.symm hx0)
  have hy_eq : y i = OMA.S_mo_342379_c2.lpNorm 2 (y i) • e u := by
    ext r; simp [u, unitOf, hy0, smul_eq_mul, e]
  have hx_eq : x j = OMA.S_mo_342379_c2.lpNorm 2 (x j) • e v := by
    ext r; simp [v, unitOf, hx0, smul_eq_mul, e]
  have hscale_lhs : OMA.S_mo_342379_c2.dot (y i) (x j) -
      OMA.S_mo_342379_c2.dot (Amat.mulVec (y i)) (Amat.mulVec (x j)) =
      (OMA.S_mo_342379_c2.lpNorm 2 (y i) * OMA.S_mo_342379_c2.lpNorm 2 (x j)) *
        (OMA.S_mo_342379_c2.dot (e u) (e v) -
          OMA.S_mo_342379_c2.dot (Amat.mulVec (e u)) (Amat.mulVec (e v))) := by
    conv_lhs => rw [hy_eq, hx_eq]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    unfold OMA.S_mo_342379_c2.dot
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
  rw [hscale_lhs, abs_mul, abs_of_pos (mul_pos hy_pos hx_pos)]
  calc (OMA.S_mo_342379_c2.lpNorm 2 (y i) * OMA.S_mo_342379_c2.lpNorm 2 (x j)) *
        |OMA.S_mo_342379_c2.dot (e u) (e v) -
          OMA.S_mo_342379_c2.dot (Amat.mulVec (e u)) (Amat.mulVec (e v))|
      ≤ (OMA.S_mo_342379_c2.lpNorm 2 (y i) * OMA.S_mo_342379_c2.lpNorm 2 (x j)) * ε :=
        mul_le_mul_of_nonneg_left hunit_bd (mul_pos hy_pos hx_pos).le
    _ = ε * OMA.S_mo_342379_c2.lpNorm 2 (y i) * OMA.S_mo_342379_c2.lpNorm 2 (x j) := by ring

end OMA_mo_342379_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_342379_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal e_1, ..., e_n bounds
    intro n k A B ε hε happrox
    let M := Aᵀ * B
    have hM_entry : ∀ i j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j| ≤ ε := by
      intro i j
      have h := happrox i j
      rw [OMA_mo_342379_c2_aux.dot_stdBasis_stdBasis, OMA_mo_342379_c2_aux.dot_mulVec_mulVec,
          OMA_mo_342379_c2_aux.mulVec_stdBasis] at h
      have hd : OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (fun r => M r j) = M i j := by
        unfold OMA.S_mo_342379_c2.dot OMA.S_mo_342379_c2.stdBasis
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri; simp [hri]
        · intro hmem; exact (hmem (Finset.mem_univ i)).elim
      rw [hd] at h
      simpa [Matrix.one_apply] using h
    constructor
    · have hfrob : ∑ i : Fin n, ∑ j : Fin n,
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j - M i j) ^ 2 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
        calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM_entry i j) 2
          _ = (n : ℝ) ^ 2 * ε ^ 2 := by simp [sq, mul_assoc]
      have hEY := OMA_mo_342379_c2_aux.eckart_young_rank_bound A B
      dsimp only [M] at hfrob
      linarith
    · intro hε1
      by_cases hn0 : n = 0
      · subst hn0; simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have htr : (n : ℝ) * (1 - ε) ≤ ∑ j : Fin n, M j j := by
        calc (n : ℝ) * (1 - ε) = ∑ _j : Fin n, (1 - ε) := by simp; ring
          _ ≤ ∑ j : Fin n, M j j := Finset.sum_le_sum fun j _ => by
              have h := hM_entry j j
              simp only [Matrix.one_apply_eq] at h
              linarith [(abs_le.mp h).2]
      have hfrob : ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 ≤
          (n : ℝ) * ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2) := by
        calc ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
            ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then (1 + ε) ^ 2 else ε ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h := hM_entry i j
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte, Matrix.one_apply_eq] at h ⊢
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2
                · linarith [(abs_le.mp h).2]
                · linarith [(abs_le.mp h).1]
              · simp only [hij, ↓reduceIte, Matrix.one_apply_ne hij, zero_sub, abs_neg] at h ⊢
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = ∑ i : Fin n, ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have : ∑ j : Fin n, (if i = j then (1 + ε) ^ 2 else ε ^ 2) =
                  (1 + ε) ^ 2 + ∑ j ∈ Finset.univ.erase i, ε ^ 2 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                congr 1
                · simp
                · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
              rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.pos_of_ne_zero hn0), Nat.cast_one]
          _ = (n : ℝ) * ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2) := by simp; ring
      have hden_pos : 0 < (1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        nlinarith
      have hcs := OMA_mo_342379_c2_aux.trace_sq_le_rank_mul_frob_sq A B
      have htr_sq : ((n : ℝ) * (1 - ε)) ^ 2 ≤ (∑ j : Fin n, M j j) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hn_pos.le (by linarith)) htr 2
      have hcomb : (n : ℝ) ^ 2 * (1 - ε) ^ 2 ≤
          (k : ℝ) * ((n : ℝ) * ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2)) := by
        calc (n : ℝ) ^ 2 * (1 - ε) ^ 2
            = ((n : ℝ) * (1 - ε)) ^ 2 := by ring
          _ ≤ (∑ j : Fin n, M j j) ^ 2 := htr_sq
          _ ≤ (k : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := hcs
          _ ≤ (k : ℝ) * ((n : ℝ) * ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2)) :=
              mul_le_mul_of_nonneg_left hfrob (Nat.cast_nonneg k)
      rw [div_le_iff₀ hden_pos]
      nlinarith
  · -- Part 2a: Hadamard lower bound for (1, inf) and (inf, 1)
    intro t ε hε
    let n := 2 ^ t
    have hn : 1 ≤ n := by dsimp only [n]; exact Nat.one_le_two_pow
    let e := Fintype.equivOfCardEq (by simp [n] : Fintype.card (Fin n) = Fintype.card (Fin t → Bool))
    let H : Matrix (Fin n) (Fin n) ℝ := fun i j => OMA_mo_342379_c2_aux.hadamardB t (e i) (e j)
    have hH_norm : ∀ j : Fin n, OMA.S_mo_342379_c2.lInfNorm (fun r => H r j) = 1 :=
      fun j => OMA_mo_342379_c2_aux.lInfNorm_eq_one_of_abs_eq_one hn
        (fun r => OMA_mo_342379_c2_aux.hadamardB_abs t (e r) (e j))
    constructor
    · refine ⟨OMA.S_mo_342379_c2.stdBasis, fun j r => H r j,
        OMA_mo_342379_c2_aux.l1Norm_stdBasis, hH_norm, fun k A B happrox => ?_⟩
      apply OMA_mo_342379_c2_aux.hadamard_frob_bound rfl A B ε hε
      intro i j
      have h := happrox i j
      rwa [OMA_mo_342379_c2_aux.l1Norm_stdBasis, hH_norm, mul_one, mul_one] at h
    · refine ⟨fun i r => H r i, OMA.S_mo_342379_c2.stdBasis,
        hH_norm, OMA_mo_342379_c2_aux.l1Norm_stdBasis, fun k A B happrox => ?_⟩
      apply OMA_mo_342379_c2_aux.hadamard_frob_bound rfl B A ε hε
      intro i j
      have h := happrox j i
      rw [hH_norm, OMA_mo_342379_c2_aux.l1Norm_stdBasis, mul_one, mul_one] at h
      have hs1 : OMA.S_mo_342379_c2.dot (fun r => H r j) (OMA.S_mo_342379_c2.stdBasis i) =
          OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (fun r => H r j) := by
        unfold OMA.S_mo_342379_c2.dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : OMA.S_mo_342379_c2.dot (A.mulVec (fun r => H r j)) (B.mulVec (OMA.S_mo_342379_c2.stdBasis i)) =
          OMA.S_mo_342379_c2.dot (B.mulVec (OMA.S_mo_342379_c2.stdBasis i)) (A.mulVec (fun r => H r j)) := by
        unfold OMA.S_mo_342379_c2.dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rwa [hs1, hs2] at h
  · -- Part 2b: Refutation of k <= C * log m / eps^2
    intro ε C hε0 hε1 hC
    have h1e : 0 < 1 - ε ^ 2 := by nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let t : ℕ := Nat.ceil (2 * C * Real.log 2 / (ε ^ 2 * (1 - ε ^ 2))) + 4
    let n := 2 ^ t
    have hn : 1 ≤ n := by dsimp only [n]; exact Nat.one_le_two_pow
    let e := Fintype.equivOfCardEq (by simp [n] : Fintype.card (Fin n) = Fintype.card (Fin t → Bool))
    let H : Matrix (Fin n) (Fin n) ℝ := fun i j => OMA_mo_342379_c2_aux.hadamardB t (e i) (e j)
    have hH_norm : ∀ j : Fin n, OMA.S_mo_342379_c2.lInfNorm (fun r => H r j) = 1 :=
      fun j => OMA_mo_342379_c2_aux.lInfNorm_eq_one_of_abs_eq_one hn
        (fun r => OMA_mo_342379_c2_aux.hadamardB_abs t (e r) (e j))
    refine ⟨n, n, OMA.S_mo_342379_c2.stdBasis, fun j r => H r j, hn, hn,
      fun i => (OMA_mo_342379_c2_aux.l1Norm_stdBasis i).le,
      fun j => (hH_norm j).le, fun k A B happrox => ?_⟩
    have hlb : (n : ℝ) * (1 - ε ^ 2) ≤ (k : ℝ) := by
      apply OMA_mo_342379_c2_aux.hadamard_frob_bound rfl A B ε hε0.le
      intro i j
      have h := happrox i j
      rwa [OMA_mo_342379_c2_aux.l1Norm_stdBasis, hH_norm, mul_one, mul_one] at h
    have hchoose : t * (t - 1) / 2 ≤ 2 ^ t := by
      have hle : Nat.choose t 2 ≤ ∑ r ∈ Finset.range (t + 1), Nat.choose t r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by dsimp only [t]; omega))
      rw [Nat.sum_range_choose t, Nat.choose_two_right] at hle
      exact hle
    have hchooseR : (t : ℝ) * ((t : ℝ) - 1) / 2 ≤ (n : ℝ) := by
      have ht1 : 1 ≤ t := by dsimp only [t]; omega
      have heven : 2 ∣ t * (t - 1) := Nat.even_mul_pred_self t |>.two_dvd
      have hnat : ((t * (t - 1) / 2 : ℕ) : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast hchoose
      have hdiv : ((t * (t - 1) / 2 : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) / 2 := by
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        push_cast; ring
      rw [hdiv, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_one] at hnat
      simpa [n] using hnat
    have ht_gt : 2 * C * Real.log 2 / (ε ^ 2 * (1 - ε ^ 2)) < (t : ℝ) - 1 := by
      have hc := Nat.le_ceil (2 * C * Real.log 2 / (ε ^ 2 * (1 - ε ^ 2)))
      have htR : (t : ℝ) = (Nat.ceil (2 * C * Real.log 2 / (ε ^ 2 * (1 - ε ^ 2))) : ℝ) + 4 := by
        simp [t]
      linarith
    have hlog_n : Real.log (n : ℝ) = (t : ℝ) * Real.log 2 := by
      rw [show (n : ℝ) = (2 : ℝ) ^ t by simp [n], Real.log_pow]
    have hstrict : C * Real.log (n : ℝ) / ε ^ 2 < (n : ℝ) * (1 - ε ^ 2) := by
      rw [hlog_n]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by dsimp only [t]; positivity
      have h1 : 2 * C * Real.log 2 < ((t : ℝ) - 1) * (ε ^ 2 * (1 - ε ^ 2)) :=
        (div_lt_iff₀ (mul_pos (pow_pos hε0 2) h1e)).mp ht_gt
      have h2 : C * ((t : ℝ) * Real.log 2) / ε ^ 2 < (t : ℝ) * ((t : ℝ) - 1) / 2 * (1 - ε ^ 2) := by
        rw [div_lt_iff₀ (pow_pos hε0 2)]
        nlinarith
      exact h2.trans_le (mul_le_mul_of_nonneg_right hchooseR h1e.le)
    exact hstrict.trans_le hlb
  · -- Part 3: Exact k >= n for (1, inf) and (inf, 1) with m = 2^n
    intro n ε hn hε0 hε1
    let e := Fintype.equivOfCardEq (by simp : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool))
    let signVec : Fin (2 ^ n) → Fin n → ℝ := fun j r => if e j r then 1 else -1
    have hsign_norm : ∀ j : Fin (2 ^ n), OMA.S_mo_342379_c2.lInfNorm (signVec j) = 1 :=
      fun j => OMA_mo_342379_c2_aux.lInfNorm_eq_one_of_abs_eq_one hn (fun r => by
        dsimp only [signVec]; split_ifs <;> norm_num)
    let padBasis : Fin (2 ^ n) → Fin n → ℝ := fun i =>
      if h : i.val < n then OMA.S_mo_342379_c2.stdBasis ⟨i.val, h⟩ else 0
    have hpad_norm : ∀ i : Fin (2 ^ n), OMA.S_mo_342379_c2.l1Norm (padBasis i) ≤ 1 := by
      intro i; dsimp only [padBasis]; split_ifs with h
      · exact (OMA_mo_342379_c2_aux.l1Norm_stdBasis _).le
      · simp [OMA.S_mo_342379_c2.l1Norm]
    have hbound : ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
        (∀ (i r : Fin n) (j : Fin (2 ^ n)),
          |OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (signVec j) -
            OMA.S_mo_342379_c2.dot (A.mulVec (OMA.S_mo_342379_c2.stdBasis i))
              (B.mulVec (signVec j))| ≤ ε) → n ≤ k := by
      intro k A B happrox
      let M := Aᵀ * B
      have hrow : ∀ i : Fin n,
          ∑ r : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i r - M i r| ≤ ε := by
        intro i
        let sgn : Fin n → Bool := fun r =>
          decide (0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i r - M i r)
        let j := e.symm sgn
        have hj : ∀ r : Fin n, signVec j r = if 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i r - M i r then 1 else -1 := by
          intro r; simp [signVec, j, sgn]
        have hdot : OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (signVec j) -
            OMA.S_mo_342379_c2.dot (A.mulVec (OMA.S_mo_342379_c2.stdBasis i)) (B.mulVec (signVec j)) =
            ∑ r : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i r - M i r| := by
          rw [OMA_mo_342379_c2_aux.dot_mulVec_mulVec]
          unfold OMA.S_mo_342379_c2.dot OMA.S_mo_342379_c2.stdBasis
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, one_mul, Matrix.mulVec, dotProduct]
              have h1 : signVec j i = ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i r * signVec j r := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro r _ hri; simp [hri.symm]
                · intro h; exact (h (Finset.mem_univ i)).elim
              rw [h1, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← sub_mul, hj r]
              split_ifs with hp
              · rw [abs_of_nonneg hp, mul_one]
              · push Not at hp; rw [abs_of_neg hp]; ring
            · intro r _ hri; simp [hri]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro r _ hri; simp [hri]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hbd := happrox i i j
        rw [hdot, abs_of_nonneg (Finset.sum_nonneg fun r _ => abs_nonneg _)] at hbd
        exact hbd
      have hinj : Function.Injective M.mulVecLin :=
        OMA_mo_342379_c2_aux.diag_dom_injective M ε hε1 hrow
      have hfac : Function.Injective B.mulVecLin := by
        intro u v huv
        apply hinj
        simp only [M, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at huv ⊢
        rw [huv]
      have hrank := LinearMap.finrank_le_finrank_of_injective hfac
      simpa using hrank
    have hn_lt : ∀ i : ℕ, i < n → i < 2 ^ n := fun i hi => hi.trans Nat.lt_two_pow_self
    constructor
    · refine ⟨padBasis, signVec, hpad_norm, hsign_norm, fun k A B happrox => ?_⟩
      apply hbound k A B
      intro i _ j
      let idx : Fin (2 ^ n) := ⟨i.val, hn_lt i.val i.isLt⟩
      have h := happrox idx j
      have hp : padBasis idx = OMA.S_mo_342379_c2.stdBasis i := by
        simp [padBasis, idx, i.isLt]
      rw [hp, OMA_mo_342379_c2_aux.l1Norm_stdBasis, hsign_norm, mul_one, mul_one] at h
      exact h
    · refine ⟨signVec, padBasis, hsign_norm, hpad_norm, fun k A B happrox => ?_⟩
      apply hbound k B A
      intro i _ j
      let idx : Fin (2 ^ n) := ⟨i.val, hn_lt i.val i.isLt⟩
      have h := happrox j idx
      have hp : padBasis idx = OMA.S_mo_342379_c2.stdBasis i := by
        simp [padBasis, idx, i.isLt]
      rw [hp, OMA_mo_342379_c2_aux.l1Norm_stdBasis, hsign_norm, mul_one, mul_one] at h
      have hs1 : OMA.S_mo_342379_c2.dot (signVec j) (OMA.S_mo_342379_c2.stdBasis i) =
          OMA.S_mo_342379_c2.dot (OMA.S_mo_342379_c2.stdBasis i) (signVec j) := by
        unfold OMA.S_mo_342379_c2.dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : OMA.S_mo_342379_c2.dot (A.mulVec (signVec j)) (B.mulVec (OMA.S_mo_342379_c2.stdBasis i)) =
          OMA.S_mo_342379_c2.dot (B.mulVec (OMA.S_mo_342379_c2.stdBasis i)) (A.mulVec (signVec j)) := by
        unfold OMA.S_mo_342379_c2.dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rwa [hs1, hs2] at h
  · -- Part 4: All Holder exponents p, q in (1, inf)
    intro n k p q A B ε hp hq hpq hε0 hε1 happrox
    exact OMA_mo_342379_c2_aux.part4_duality A B hp hq hpq hε0 hε1 happrox
  · -- Part 5: Positive Gaussian JL bound at p = 2
    intro n m y x ε hn hm hε0 hε1
    exact OMA_mo_342379_c2_aux.part5_jl y x ε hn hm hε0 hε1
  · -- Part 6: Parent mo-342379 verbatim
    intro ε a b c d hε0 hε1 h1 h2 h3 h4
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3' := abs_le.mp h3
    have h4' := abs_le.mp h4
    have hdet : (a * c) * (b * d) = (a * d) * (b * c) := by ring
    have hlo : (1 - ε) ^ 2 ≤ (a * c) * (b * d) := by nlinarith
    have hhi : (a * d) * (b * c) ≤ ε ^ 2 := by nlinarith
    nlinarith
