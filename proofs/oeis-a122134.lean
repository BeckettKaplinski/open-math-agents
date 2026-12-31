import OMAStatements.S_oeis_a122134

/-!
Proof of Wiseman's interpretation of A122134 (known result, Connor 1975).
Shift the parts: `y j = w j + (k - j / 2)` turns the partitions in `wisemanSet n k` into antitone
tuples `w` of length `2k` with sum `n - k (k+1)`, which are counted by
`prod_{i < 2k} (1 - x^(i+1))^(-1)` via the recursion `P (j+1) = P j + x^(j+1) P (j+1)`.
-/

namespace OMA.S_oeis_a122134

open PowerSeries Finset

theorem anti_of_adj {m : ℕ} (f : Fin m → ℕ)
    (h : ∀ i (hi : i + 1 < m), f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩) : Antitone f := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ _ => exact Fin.antitone_iff_succ_le.mpr fun i => h i (by omega)

/-- Antitone tuples of length `j` with sum `m`. -/
def Aset (j m : ℕ) : Finset (Fin j → ℕ) :=
  (Finset.Nat.antidiagonalTuple j m).filter fun w => Antitone w

theorem mem_Aset {j m : ℕ} {w : Fin j → ℕ} : w ∈ Aset j m ↔ ∑ i, w i = m ∧ Antitone w := by
  simp [Aset, Finset.Nat.mem_antidiagonalTuple]

theorem card_Aset_succ (j m : ℕ) :
    (Aset (j + 1) m).card = (Aset j m).card +
      (if j + 1 ≤ m then (Aset (j + 1) (m - (j + 1))).card else 0) := by
  have pos (w : Fin (j+1) → ℕ) (hw : w ∈ Aset (j+1) m) (hz : w (Fin.last j) ≠ 0) :
      (∀ i, 1 ≤ w i) ∧ j+1 ≤ m := by
    obtain ⟨rfl,a⟩ := mem_Aset.mp hw
    have p : ∀ i, 1 ≤ w i := fun i => (Nat.one_le_iff_ne_zero.mpr hz).trans (a (Fin.le_last i))
    exact ⟨p,by simpa using (sum_le_sum (s:=univ) (f:=fun _ => 1) fun i _ => p i)⟩
  rw [← card_filter_add_card_filter_not (s := Aset (j+1) m) (fun w => w (Fin.last j)=0)]
  congr 1
  · apply card_nbij' (fun w => Fin.init w) (fun v => Fin.snoc v 0)
    · intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      obtain ⟨q,a⟩ := mem_Aset.mp hw
      rw [Fin.sum_univ_castSucc,e,add_zero] at q
      exact mem_Aset.mpr ⟨by simpa [Fin.init] using q,
        fun _ _ h => a (Fin.castSucc_le_castSucc_iff.mpr h)⟩
    · intro v hv
      obtain ⟨q,a⟩ := mem_Aset.mp hv
      refine mem_filter.mpr ⟨mem_Aset.mpr ⟨?_,?_⟩,by simp⟩
      · rw [Fin.sum_univ_castSucc];simpa using q
      · intro x y h
        cases y using Fin.lastCases
        · simp
        · cases x using Fin.lastCases
          · exact ((Fin.castSucc_lt_last _).not_ge h).elim
          · simpa using a (Fin.castSucc_le_castSucc_iff.mp h)
    · intro w hw
      have e := (mem_filter.mp hw).2
      simpa only [← e] using Fin.snoc_init_self w
    · intro v _;simp
  · split_ifs with h
    · apply card_nbij' (fun w i => w i-1) (fun v i => v i+1)
      · intro w hw
        obtain ⟨hw,e⟩ := mem_filter.mp hw
        have p := (pos w hw e).1
        obtain ⟨q,a⟩ := mem_Aset.mp hw
        refine mem_Aset.mpr ⟨?_,fun x y l => Nat.sub_le_sub_right (a l) 1⟩
        simp [sum_tsub_distrib _ (fun i _ => p i),q]
      · intro v hv
        obtain ⟨q,a⟩ := mem_Aset.mp hv
        refine mem_filter.mpr ⟨mem_Aset.mpr ⟨?_,fun x y l => Nat.add_le_add_right (a l) 1⟩,by simp⟩
        simp [sum_add_distrib,q,Nat.sub_add_cancel h]
      · intro w hw
        obtain ⟨hw,e⟩ := mem_filter.mp hw
        exact funext fun i => Nat.sub_add_cancel ((pos w hw e).1 i)
      · intro v _;simp
    · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e => h (pos w hw e).2)

theorem card_Aset_zero (m : ℕ) : (Aset 0 m).card = if m = 0 then 1 else 0 := by
  cases m <;> rfl

noncomputable def P (j : ℕ) : PowerSeries ℚ := ∏ i ∈ range j, (1 - X ^ (i + 1))⁻¹

theorem P_succ (j : ℕ) : P (j + 1) = P j + X ^ (j + 1) * P (j + 1) := by
  have hc : constantCoeff ((1 : PowerSeries ℚ) - X ^ (j + 1)) ≠ 0 := by simp
  have h1 : P (j + 1) * (1 - X ^ (j + 1)) = P j := by
    rw [P, prod_range_succ, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one, P]
  linear_combination h1

theorem coeff_P (j m : ℕ) : coeff m (P j) = ((Aset j m).card : ℚ) := by
  induction j generalizing m with
  | zero =>
    rw [card_Aset_zero, P, prod_range_zero, coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      rw [P_succ, map_add, coeff_X_pow_mul', card_Aset_succ, ih]
      split_ifs with h
      · rw [ihm (m - (j + 1)) (by omega)]; push_cast; ring
      · simp

theorem mem_wisemanSet {n k : ℕ} {y : Fin (2 * k) → ℕ} : y ∈ wisemanSet n k ↔
    ∑ i, y i = n ∧ Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin (2 * k), ∀ h : (j : ℕ) + 1 < 2 * k, Odd (j : ℕ) → y j ≠ y ⟨j + 1, h⟩ := by
  simp [wisemanSet, Finset.Nat.mem_antidiagonalTuple]

theorem sum_shift (k : ℕ) : ∑ j : Fin (2 * k), (k - (j : ℕ) / 2) = k * (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => k - j / 2) (2 * k)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have : ∑ x ∈ range (2 * k), (k + 1 - x / 2) = ∑ x ∈ range (2 * k), ((k - x / 2) + 1) :=
      sum_congr rfl fun x hx => by have := mem_range.mp hx; omega
    rw [this, sum_add_distrib, ih]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    ring_nf
    omega

theorem shifted {n k : ℕ} {y : Fin (2 * k) → ℕ} (hy : y ∈ wisemanSet n k) :
    Antitone (fun j => y j + (j:ℕ)/2) := by
  obtain ⟨_,a,_,e⟩ := mem_wisemanSet.mp hy
  apply anti_of_adj
  intro i hi
  have h := a (show (⟨i,by omega⟩ : Fin (2*k)) ≤ ⟨i+1,hi⟩ from Fin.mk_le_mk.mpr (Nat.le_succ i))
  have g := e ⟨i,by omega⟩ hi
  simp only [Nat.odd_iff] at g
  simp only
  omega

theorem lower_bound {n k : ℕ} {y : Fin (2 * k) → ℕ} (hy : y ∈ wisemanSet n k) :
    ∀ j : Fin (2 * k), k - (j : ℕ) / 2 ≤ y j := by
  intro j
  have bound := j.isLt
  let t : Fin (2*k) := ⟨(2*k)-1,by omega⟩
  have a := shifted hy (show j ≤ t by simp only [Fin.le_def,t];omega)
  have p := (mem_wisemanSet.mp hy).2.2.1 t
  simp only [t] at a p
  omega

theorem card_wiseman (n k : ℕ) (h : k * (k + 1) ≤ n) :
    (wisemanSet n k).card = (Aset (2 * k) (n - k * (k + 1))).card := by
  apply card_nbij' (fun (y : Fin (2 * k) → ℕ) (j : Fin (2 * k)) => y j - (k - (j : ℕ) / 2))
    (fun (w : Fin (2 * k) → ℕ) (j : Fin (2 * k)) => w j + (k - (j : ℕ) / 2))
  · intro y hy
    have t := shifted hy
    have hlb := lower_bound hy
    rw [mem_coe, mem_wisemanSet] at hy
    obtain ⟨hs, ha, hpos, hne⟩ := hy
    rw [mem_coe, mem_Aset]
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [sum_tsub_distrib _ (fun j _ => hlb j),hs,sum_shift]
    · apply anti_of_adj
      intro i hi
      have p := t (show (⟨i,by omega⟩ : Fin (2*k)) ≤ ⟨i+1,hi⟩ from Fin.mk_le_mk.mpr (Nat.le_succ i))
      simp only at p ⊢
      omega
  · intro w hw
    rw [mem_coe, mem_Aset] at hw
    obtain ⟨hs, ha⟩ := hw
    rw [mem_coe, mem_wisemanSet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib, sum_shift, hs]
      omega
    · apply anti_of_adj
      intro i hi
      have h3 : w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ i))
      simp only
      omega
    · intro j
      have := j.2
      simp only
      omega
    · intro j hj ho
      have h3 : w ⟨j + 1, hj⟩ ≤ w j := ha (Fin.mk_le_mk.mpr (Nat.le_succ j))
      simp only
      obtain ⟨t, ht⟩ := ho
      omega
  · intro y hy
    have hlb := lower_bound hy
    funext j
    simp only
    exact Nat.sub_add_cancel (hlb j)
  · intro w _
    funext j
    simp

theorem wiseman_empty (n k : ℕ) (h : n < k * (k + 1)) : (wisemanSet n k).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro y hy
  have hlb := lower_bound hy
  rw [mem_wisemanSet] at hy
  have : ∑ j : Fin (2 * k), (k - (j : ℕ) / 2) ≤ ∑ j, y j := sum_le_sum fun j _ => hlb j
  rw [sum_shift, hy.1] at this
  omega

theorem solution_main : ∀ n : ℕ, (wiseman n : ℚ) = a n := by
  intro n
  rw [wiseman, a, map_sum, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_X_pow_mul']
  have e : k ^ 2 + k = k * (k + 1) := by ring
  rw [e]
  split_ifs with h
  · rw [card_wiseman n k h]
    exact (coeff_P (2 * k) _).symm
  · rw [wiseman_empty n k (by omega)]
    simp

end OMA.S_oeis_a122134

theorem OMA.solution : type_of% @OMA.S_oeis_a122134.main := OMA.S_oeis_a122134.solution_main
