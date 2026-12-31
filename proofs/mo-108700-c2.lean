import OMAStatements.S_mo_108700_c2

open OMA.S_mo_108700_c2

namespace ArrowProof

private theorem exactRound {p : ℕ} {x : ℝ} (h : Binary p x) : Round p x x := by
  refine ⟨h, fun z _ hz => ?_⟩
  simpa using abs_pos.mpr (sub_ne_zero.mpr hz.symm)

private theorem power (p : ℕ) (e : ℤ) : Binary p ((2 : ℝ)^e) := by
  refine Or.inr ⟨e, 0, by positivity, ?_⟩
  rw [abs_of_pos (by positivity)]
  simp

private theorem oneB (p : ℕ) : Binary p 1 := by
  simpa using power p 0

private theorem gap {p : ℕ} {z : ℝ} (hz : Binary p z) (h : z < 1) :
    z ≤ 1 - 1 / (2 * 2^p) := by
  have hp : (1 : ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  have hp' : (0 : ℝ) < 2^p := by positivity
  have hn : (0 : ℝ) ≤ 1 - 1 / (2 * 2^p) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_cases hz' : z ≤ 0
  · exact hz'.trans hn
  rcases hz with rfl | ⟨e,m,hm,he⟩
  · exact hn
  rw [abs_of_pos (lt_of_not_ge hz')] at he
  have he' : e ≤ -1 := by
    by_contra! he'
    have hu : (1 : ℝ) ≤ 2^e := one_le_zpow₀ (by norm_num) (by omega)
    have hm' : (0 : ℝ) ≤ m / 2^p := by positivity
    nlinarith
  have ht : (2 : ℝ)^e ≤ 1/2 := by
    simpa using (zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) he')
  have hm' : (m : ℝ) + 1 ≤ 2^p := by exact_mod_cast (Nat.succ_le_of_lt hm)
  rw [he]
  calc
    _ ≤ (1 + (m : ℝ) / 2^p) * (1/2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by field_simp; linarith

private theorem lost {p k : ℕ} (h : p + 2 < k + k) :
    Round p (1 - (2 : ℝ)^(-(k : ℤ)) * 2^(-(k : ℤ))) 1 := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← neg_add, zpow_neg, ← Nat.cast_add,
    zpow_natCast]
  have hs : (2 : ℝ)^(p+2) < 2^(k+k) := pow_lt_pow_right₀ (by norm_num) h
  rw [pow_add] at hs
  have hd : (2 : ℝ) * (2^(k+k))⁻¹ < 1 / (2 * 2^p) := by
    field_simp
    linarith
  have hi : (0 : ℝ) < (2^(k+k))⁻¹ := by positivity
  refine ⟨oneB p, fun z hz hne => ?_⟩
  rw [abs_of_nonpos (by linarith : (1 : ℝ) - (2^(k+k))⁻¹ - 1 ≤ 0)]
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact lt_of_lt_of_le (by linarith [gap hz hl]) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private noncomputable def arrow (b : ℝ) (n : ℕ) : Mat n
  | none, none => 1
  | some _, none => b
  | none, some _ => b
  | some i, some j => if i = j then 1 else 0

private theorem inputs {p : ℕ} {b : ℝ} (hb : Binary p b) {n : ℕ} (i j : Idx n) :
    Binary p (arrow b n i j) := by
  cases i <;> cases j <;> simp [arrow, hb, oneB]
  split
  · exact oneB p
  · exact Or.inl rfl

private theorem passes {p : ℕ} {b : ℝ} (hb : Binary p b)
    (hbb : Binary p (b*b)) (hl : Round p (1-b*b) 1) (n : ℕ) :
    Pass p n (arrow b n) := by
  have hr := exactRound (oneB p)
  have hz : Round p 0 0 := exactRound (Or.inl rfl)
  induction n with
  | zero =>
    rw [Pass]
    exact ⟨zero_lt_one, 1, by simpa [arrow] using hr, zero_lt_one⟩
  | succ n ih =>
    rw [Pass]
    let v : Idx n → ℝ := fun i => Option.elim i b (fun _ => 0)
    refine ⟨by simp [arrow], 1, v, arrow b n, by simpa [arrow] using hr,
      zero_lt_one, ?_, ?_, ih⟩
    · intro i
      cases i
      · simpa [tailIdx, arrow, v] using exactRound hb
      · simpa [tailIdx, arrow, v] using hz
    · intro i j
      cases i with
      | none =>
        cases j with
        | none => exact ⟨b*b, exactRound hbb, hl⟩
        | some j => exact ⟨0, by simpa [v] using hz, by simpa [tailIdx, arrow] using exactRound hb⟩
      | some i =>
        refine ⟨0, by simpa [v] using hz, ?_⟩
        cases j with
        | none => simpa [tailIdx, arrow] using exactRound hb
        | some j =>
          simpa [tailIdx, arrow] using exactRound (inputs hb (some i) (some j))

private theorem eigen {n : ℕ} {b : ℝ} (hn : (n : ℝ) * b * b = 4)
    (s : ℝ) (hs : s^2 = 1) :
    ∃ x, x ≠ 0 ∧ (arrow b n).mulVec x = (1 + 2*s) • x := by
  let x : Idx n → ℝ := fun i => Option.elim i 1 (fun _ => s*b/2)
  refine ⟨x, ?_, ?_⟩
  · intro h
    have := congrFun h none
    simp [x] at this
  · funext i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    cases i with
    | none =>
      simp [arrow, x]
      linear_combination s / 2 * hn
    | some i =>
      simp [arrow, x, ite_mul]
      linear_combination -b * hs

end ArrowProof

open ArrowProof

theorem OMA.solution : type_of% @OMA.S_mo_108700_c2.main := by
  intro p k _ h
  let b := (2 : ℝ)^(-(k : ℤ))
  let n := 4 * 2^(k+k)
  have hb : Binary p b := power p _
  have hbb : Binary p (b*b) := by
    unfold b
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact power p _
  have hn : (n : ℝ) * b * b = 4 := by
    simp only [n, b, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, zpow_neg,
      zpow_natCast, pow_add]
    field_simp
  refine ⟨arrow b n, ?_, ?_, inputs hb, passes hb hbb (lost h) n, ?_, ?_⟩
  · unfold Matrix.IsSymm
    ext i j
    cases i <;> cases j <;> simp [arrow, eq_comm]
  · intro i
    cases i <;> simp [arrow]
  · have he := eigen hn (-1) (by norm_num)
    rw [show (1 : ℝ) + 2 * (-1) = -1 by norm_num] at he
    exact he
  · have he := eigen hn 1 (by norm_num)
    rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at he
    exact he
