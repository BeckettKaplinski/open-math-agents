import OMAStatements.S_oeis_a122135

/-!
Proof of Wiseman's interpretation of A122135 (known result, Connor 1975).
Shift the parts: `y j = w j + ((L+1)/2 - j/2)` turns the partitions in `wisemanSet n L` into
antitone tuples `w` of length `L` with sum `n - sh L`, where `sh (2k) = k (k+1)` and
`sh (2k+1) = k (k+1) + 2k + 1`. These are counted by `P L = prod_{i < L} (1 - x^(i+1))^(-1)`
(recursion `P (j+1) = P j + x^(j+1) P (j+1)`), and the same recursion gives
`x^(k^2+k) P (2k+1) = x^(sh (2k)) P (2k) + x^(sh (2k+1)) P (2k+1)`.
-/

namespace OMA.S_oeis_a122135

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

theorem mem_wisemanSet {n L : ℕ} {y : Fin L → ℕ} : y ∈ wisemanSet n L ↔
    ∑ i, y i = n ∧ Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin L, ∀ h : (j : ℕ) + 1 < L, Odd (j : ℕ) → y j ≠ y ⟨j + 1, h⟩ := by
  simp [wisemanSet, Finset.Nat.mem_antidiagonalTuple]

/-- Total shift. -/
def sh (L : ℕ) : ℕ := ∑ j : Fin L, ((L + 1) / 2 - (j : ℕ) / 2)

theorem sum_shift (k : ℕ) : ∑ j ∈ range (2 * k), (k - j / 2) = k * (k + 1) := by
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

theorem sh_even (k : ℕ) : sh (2 * k) = k * (k + 1) := by
  rw [sh, Fin.sum_univ_eq_sum_range (fun j => (2 * k + 1) / 2 - j / 2) (2 * k), ← sum_shift]
  exact sum_congr rfl fun x hx => by omega

theorem sh_odd (k : ℕ) : sh (2 * k + 1) = k * (k + 1) + (2 * k + 1) := by
  rw [sh, Fin.sum_univ_eq_sum_range (fun j => (2 * k + 1 + 1) / 2 - j / 2) (2 * k + 1),
    sum_range_succ, ← sum_shift]
  have : ∑ x ∈ range (2 * k), ((2 * k + 1 + 1) / 2 - x / 2) = ∑ x ∈ range (2 * k), ((k - x / 2) + 1) :=
    sum_congr rfl fun x hx => by have := mem_range.mp hx; omega
  rw [this, sum_add_distrib]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  omega

theorem sh_ge (L : ℕ) : L ≤ sh L := by
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · rw [sh_even]; rcases k with _ | k
    · simp
    · nlinarith
  · rw [sh_odd]; nlinarith

theorem shifted {n L : ℕ} {y : Fin L → ℕ} (hy : y ∈ wisemanSet n L) :
    Antitone (fun j => y j + (j:ℕ)/2) := by
  obtain ⟨_,a,_,e⟩ := mem_wisemanSet.mp hy
  apply anti_of_adj
  intro i hi
  have h := a (show (⟨i,by omega⟩ : Fin L) ≤ ⟨i+1,hi⟩ from Fin.mk_le_mk.mpr (Nat.le_succ i))
  have g := e ⟨i,by omega⟩ hi
  simp only [Nat.odd_iff] at g
  simp only
  omega

theorem lower_bound {n L : ℕ} {y : Fin L → ℕ} (hy : y ∈ wisemanSet n L) :
    ∀ j : Fin L, (L + 1) / 2 - (j : ℕ) / 2 ≤ y j := by
  intro j
  have bound := j.isLt
  let t : Fin L := ⟨L-1,by omega⟩
  have a := shifted hy (show j ≤ t by simp only [Fin.le_def,t];omega)
  have p := (mem_wisemanSet.mp hy).2.2.1 t
  simp only [t] at a p
  omega

theorem card_wiseman (n L : ℕ) (h : sh L ≤ n) :
    (wisemanSet n L).card = (Aset L (n - sh L)).card := by
  apply card_nbij' (fun (y : Fin L → ℕ) (j : Fin L) => y j - ((L + 1) / 2 - (j : ℕ) / 2))
    (fun (w : Fin L → ℕ) (j : Fin L) => w j + ((L + 1) / 2 - (j : ℕ) / 2))
  · intro y hy
    have t := shifted hy
    have hlb := lower_bound hy
    rw [mem_coe, mem_wisemanSet] at hy
    obtain ⟨hs, ha, hpos, hne⟩ := hy
    rw [mem_coe, mem_Aset]
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [sum_tsub_distrib _ (fun j _ => hlb j),hs,← sh]
    · apply anti_of_adj
      intro i hi
      have p := t (show (⟨i,by omega⟩ : Fin L) ≤ ⟨i+1,hi⟩ from Fin.mk_le_mk.mpr (Nat.le_succ i))
      simp only at p ⊢
      omega
  · intro w hw
    rw [mem_coe, mem_Aset] at hw
    obtain ⟨hs, ha⟩ := hw
    rw [mem_coe, mem_wisemanSet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib, ← sh, hs]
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

theorem wiseman_empty (n L : ℕ) (h : n < sh L) : (wisemanSet n L).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro y hy
  have hlb := lower_bound hy
  rw [mem_wisemanSet] at hy
  have : ∑ j : Fin L, ((L + 1) / 2 - (j : ℕ) / 2) ≤ ∑ j, y j := sum_le_sum fun j _ => hlb j
  rw [← sh, hy.1] at this
  omega

theorem card_coeff (n L : ℕ) : ((wisemanSet n L).card : ℚ) = coeff n (X ^ sh L * P L) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [card_wiseman n L h]
    exact (coeff_P L _).symm
  · rw [wiseman_empty n L (by omega)]
    simp

theorem gf_sum (K : ℕ) : ∑ k ∈ range K, (X : PowerSeries ℚ) ^ (k ^ 2 + k) * P (2 * k + 1) =
    ∑ L ∈ range (2 * K), X ^ sh L * P L := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, sh_even, sh_odd]
    have hP := P_succ (2 * K)
    rw [add_assoc]
    congr 1
    rw [show K ^ 2 + K = K * (K + 1) by ring]
    conv_lhs => rw [hP]
    ring

theorem solution_main : ∀ n : ℕ, (wiseman n : ℚ) = a n := by
  intro n
  have e : a n = coeff n (∑ k ∈ range (n + 1), (X : PowerSeries ℚ) ^ (k ^ 2 + k) * P (2 * k + 1)) :=
    rfl
  rw [e, gf_sum, wiseman, Nat.cast_sum, show 2 * (n + 1) = (n + 1) + (n + 1) by ring,
    sum_range_add (fun L => (X : PowerSeries ℚ) ^ sh L * P L) (n + 1) (n + 1), map_add, map_sum,
    map_sum]
  have z : ∑ x ∈ range (n + 1), coeff n (X ^ sh (n + 1 + x) * P (n + 1 + x)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    have := sh_ge (n + 1 + x)
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [z, add_zero]
  exact sum_congr rfl fun L _ => card_coeff n L

end OMA.S_oeis_a122135

theorem OMA.solution : type_of% @OMA.S_oeis_a122135.main := OMA.S_oeis_a122135.solution_main
