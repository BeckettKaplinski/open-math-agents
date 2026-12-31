import OMAStatements.S_oeis_a392132_c2

/-!
每个置换 σ 对应 k 个满足 σ i < i 的位置，其循环位移总和为 nk。
先记录这 k 对位置和值，再从大到小处理其余位置。在位置 i 处，
未用且不小于 i 的值至多有 k+1 个。这给出 n^(2k) (k+1)^n 的计数上界。
Pell 数的增长使每个置换的归一化权重至多为 (9/20)^(nk)。
-/

open Equiv Finset Filter
open OMA.S_oeis_a392132_c2

namespace OMA.P_oeis_a392132_c2
noncomputable section

variable {n : ℕ}

private def drops (σ : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => σ i < i

private def digit (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  if σ i < i then 0 else ((Ioi (σ i)) \ (Ioi i).image σ).card

private lemma digit_le (σ : Perm (Fin n)) (i : Fin n) :
    digit σ i ≤ (drops σ).card := by
  unfold digit
  split
  · exact Nat.zero_le _
  next h =>
    have sub : ((Ioi i) \ drops σ).image σ ⊆ Ioi i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      obtain ⟨hj₁, hj₂⟩ := mem_sdiff.mp hj
      apply mem_Ioi.mpr
      apply lt_of_lt_of_le (mem_Ioi.mp hj₁)
      exact le_of_not_gt fun hlt => hj₂ (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    calc
      _ ≤ ((Ioi i) \ ((Ioi i) \ drops σ).image σ).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
        refine mem_sdiff.mpr ⟨mem_Ioi.mpr ((le_of_not_gt h).trans_lt (mem_Ioi.mp hx₁)), ?_⟩
        exact fun hm => hx₂ (image_mono σ sdiff_subset hm)
      _ = (Ioi i).card - ((Ioi i) \ drops σ).card := by
        rw [card_sdiff_of_subset sub, card_image_of_injective _ σ.injective]
      _ ≤ _ := by
        have := le_card_sdiff (drops σ) (Ioi i)
        omega

private def encode (σ : Perm (Fin n)) : Finset (Fin n × Fin n) × (Fin n → ℕ) :=
  ((drops σ).image (fun i => (i, σ i)), digit σ)

private lemma digit_strict {σ τ : Perm (Fin n)} {i : Fin n}
    (h : ∀ j, i < j → σ j = τ j) (hi : i ≤ σ i) (hlt : σ i < τ i) :
    digit τ i < digit σ i := by
  have he : (Ioi i).image σ = (Ioi i).image τ :=
    image_congr (fun j hj => h j (mem_Ioi.mp hj))
  rw [digit, if_neg (not_lt.mpr (hi.trans hlt.le)), digit, if_neg (not_lt.mpr hi), he]
  apply card_lt_card
  have sub : Ioi (τ i) \ (Ioi i).image τ ⊆ Ioi (σ i) \ (Ioi i).image τ := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_Ioi.mpr (hlt.trans (mem_Ioi.mp ha)), hb⟩
  refine (ssubset_iff_of_subset sub).mpr ⟨τ i, mem_sdiff.mpr ⟨mem_Ioi.mpr hlt, ?_⟩, ?_⟩
  · intro hm
    obtain ⟨j,hj,heq⟩ := mem_image.mp hm
    exact (mem_Ioi.mp hj).ne (τ.injective heq).symm
  · simp

private lemma encode_injective : Function.Injective (encode (n := n)) := by
  intro σ τ he
  have hgraph := congrArg Prod.fst he
  change (drops σ).image (fun i => (i, σ i)) = (drops τ).image (fun i => (i, τ i)) at hgraph
  have hd : digit σ = digit τ := congrArg Prod.snd he
  by_contra hne
  let s := univ.filter (fun i => σ i ≠ τ i)
  have hs : s.Nonempty := by
    by_contra hem
    apply hne
    apply Equiv.ext
    intro i
    by_contra hi
    exact hem ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.max' hs
  have hi : σ i ≠ τ i := (mem_filter.mp (s.max'_mem hs)).2
  have h : ∀ j, i < j → σ j = τ j := by
    intro j hj
    by_contra hj'
    exact hj.not_ge (le_max' s j (mem_filter.mpr ⟨mem_univ _, hj'⟩))
  have good : ∀ {f g : Perm (Fin n)}, (drops f).image (fun j => (j, f j)) =
      (drops g).image (fun j => (j, g j)) → f i ≠ g i → i ≤ f i := by
    intro f g hg hfg
    by_contra! hfi
    have hm : (i, f i) ∈ (drops f).image (fun j => (j, f j)) :=
      mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hfi⟩, rfl⟩
    rw [hg] at hm
    obtain ⟨j, -, heq⟩ := mem_image.mp hm
    obtain ⟨rfl,heq'⟩ := Prod.mk.inj heq
    exact hfg heq'.symm
  rcases lt_or_gt_of_ne hi with hl | hl
  · exact (digit_strict h (good hgraph hi) hl).ne (congrFun hd i).symm
  · exact (digit_strict (fun j hj => (h j hj).symm) (good hgraph.symm hi.symm) hl).ne
      (congrFun hd i)

private lemma count_bound (s : Finset (Perm (Fin n))) (k : ℕ)
    (hs : ∀ σ ∈ s, (drops σ).card = k) :
    s.card ≤ (n ^ 2) ^ k * (2 ^ k) ^ n := by
  let t := (univ : Finset (Fin n × Fin n)).powersetCard k
  let u := Fintype.piFinset (fun _ : Fin n => range (k+1))
  calc
    _ ≤ (t ×ˢ u).card := by
      refine card_le_card_of_injOn encode ?_ encode_injective.injOn
      intro σ hσ
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        Fintype.mem_piFinset.mpr ?_⟩
      · change ((drops σ).image (fun i => (i, σ i))).card = k
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hs σ hσ]
      · intro i
        exact mem_range.mpr (Nat.lt_succ_of_le ((digit_le σ i).trans_eq (hs σ hσ)))
    _ = (n ^ 2).choose k * (k+1) ^ n := by
      simp [t, u, card_powersetCard, Fintype.card_piFinset, sq]
    _ ≤ _ := Nat.mul_le_mul (Nat.choose_le_pow _ _)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)) _)


private lemma displacement (σ : Perm (Fin n)) :
    ∑ i, (σ i - i).val = n * (drops σ).card := by
  have step (i : Fin n) :
      (σ i - i).val + i.val = n * (if σ i < i then 1 else 0) + (σ i).val := by
    split
    next h =>
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega), mul_one]
      omega
    next h =>
      rw [Fin.sub_val_of_le (le_of_not_gt h), mul_zero]
      omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, Equiv.sum_comp σ Fin.val] at h
  exact Nat.add_right_cancel h

private lemma drops_pos (σ : Perm (Fin n)) (hσ : σ ≠ 1) : 0 < (drops σ).card := by
  by_contra! hz
  have hs := displacement σ
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hs
  apply hσ
  apply Equiv.ext
  intro i
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  have hi : (σ i - i).val = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs i (mem_univ _)
  exact sub_eq_zero.mp (Fin.ext (by simpa using hi) : σ i - i = 0)

private lemma pell_rec (m : ℕ) : pell (m+2) = 2 * pell (m+1) + pell m := by
  rw [pell]

private lemma pell_mono : StrictMono pell := by
  apply strictMono_nat_of_lt_succ
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pell_rec m]
    omega

private lemma pell_pos {m : ℕ} (hm : 0 < m) : 0 < (pell m : ℝ) := by
  have h := pell_mono hm
  rw [pell] at h
  exact_mod_cast h

private lemma pell_step {m : ℕ} (hm : 2 ≤ m) :
    (pell m : ℝ) ≤ (9/20 : ℝ) * pell (m+1) := by
  have h : 20 * pell m ≤ 9 * pell (m+1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hmono : pell m < pell (m+1) := pell_mono (Nat.lt_succ_self m)
    rw [pell_rec (m+1), pell_rec m]
    omega
  have h' : (20:ℝ) * pell m ≤ 9 * pell (m+1) := by exact_mod_cast h
  linarith

private lemma pell_decay {m : ℕ} (hm : 3 ≤ m) (r : ℕ) :
    (pell (m-r) : ℝ) ≤ (9/20 : ℝ)^r * pell m := by
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    by_cases hr : 3 ≤ r
    · rw [Nat.sub_eq_zero_of_le hr, pell, Nat.cast_zero]
      positivity
    · interval_cases r <;> norm_num [pell]
  | succ m hm ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]
      exact (ih r).trans (mul_le_mul_of_nonneg_left (pell_step (by omega)) (by positivity))

private def weight (σ : Perm (Fin n)) : ℝ :=
  (∏ i, (circ n (σ i) i : ℝ)) / (pell (n-1) : ℝ)^n

private lemma weight_one (hn : 4 ≤ n) : weight (1 : Perm (Fin n)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hp : (pell (n-1) : ℝ) ≠ 0 := (pell_pos (by omega)).ne'
  simp [weight, circ, Matrix.circulant_apply, hp]

private lemma weight_bound (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    |weight σ| ≤ (9/20 : ℝ)^(n * (drops σ).card) := by
  have hp : 0 < (pell (n-1) : ℝ) := pell_pos (by omega)
  simp only [weight, circ, Matrix.circulant_apply, Int.cast_natCast]
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∏ i, ((9/20 : ℝ)^(σ i - i).val * pell (n-1)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      exact fun i _ => pell_decay (by omega) _
    _ = _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, displacement, prod_const, card_univ,
        Fintype.card_fin]


private def ratioBound (n : ℕ) : ℝ := (n : ℝ)^2 * (9/10 : ℝ)^n

private lemma group_bound (hn : 4 ≤ n) (s : Finset (Perm (Fin n))) (k : ℕ)
    (hs : ∀ σ ∈ s, (drops σ).card = k) :
    ∑ σ ∈ s, |weight σ| ≤ ratioBound n ^ k := by
  have hcard : (s.card : ℝ) ≤ ((n : ℝ)^2)^k * ((2:ℝ)^k)^n := by
    exact_mod_cast count_bound s k hs
  calc
    _ ≤ ∑ _σ ∈ s, (9/20 : ℝ)^(n*k) := by
      apply sum_le_sum
      intro σ hσ
      simpa only [hs σ hσ] using weight_bound hn σ
    _ = (s.card : ℝ) * (9/20 : ℝ)^(n*k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ)^2)^k * ((2:ℝ)^k)^n * (9/20 : ℝ)^(n*k) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [ratioBound, mul_pow, ← pow_mul (9/10 : ℝ),
        show (9/10 : ℝ) = 2 * (9/20) by norm_num, mul_pow, ← pow_mul (2 : ℝ),
        Nat.mul_comm k n, mul_assoc]

private lemma error_bound (hn : 4 ≤ n) (hr : ratioBound n ≤ 1) :
    ∑ σ ∈ (univ : Finset (Perm (Fin n))).erase 1, |weight σ| ≤
      (n : ℝ)^3 * (9/10 : ℝ)^n := by
  let s := (univ : Finset (Perm (Fin n))).erase 1
  have hmem : ∀ σ ∈ s, (drops σ).card ∈ Icc 1 n := by
    intro σ hσ
    refine mem_Icc.mpr ⟨drops_pos σ (mem_erase.mp hσ).1, ?_⟩
    simpa using card_le_univ (drops σ)
  have hr₀ : 0 ≤ ratioBound n := by unfold ratioBound; positivity
  rw [← sum_fiberwise_of_maps_to hmem]
  calc
    _ ≤ ∑ _k ∈ Icc 1 n, ratioBound n := by
      apply sum_le_sum
      intro k hk
      refine (group_bound hn _ k (fun σ hσ => (mem_filter.mp hσ).2)).trans ?_
      simpa only [pow_one] using
        pow_le_pow_of_le_one hr₀ hr (mem_Icc.mp hk).1
    _ = _ := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ratioBound]
      ring

private lemma weighted_sum_limit
    (c : ∀ n : ℕ, Perm (Fin n) → ℝ)
    (hc : ∀ n, c n 1 = 1) (habs : ∀ n σ, |c n σ| = 1) :
    Tendsto (fun n => ∑ σ : Perm (Fin n), c n σ * weight σ) atTop (nhds 1) := by
  have hr : Tendsto ratioBound atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
  have he : Tendsto (fun n : ℕ => (n : ℝ)^3 * (9/10 : ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_ge_atTop 4, hr.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  have hid : c n 1 * weight (1 : Perm (Fin n)) = 1 := by rw [hc, weight_one hn, one_mul]
  rw [Real.norm_eq_abs, ← hid, ← sum_erase_eq_sub (mem_univ (1 : Perm (Fin n)))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul, habs, one_mul]
  exact error_bound hn (le_of_lt h)

private lemma permanent_limit :
    Tendsto (fun n => (a n : ℝ) / (pell (n-1) : ℝ)^n) atTop (nhds 1) := by
  have h := weighted_sum_limit (fun _ _ => 1) (fun _ => rfl) (fun _ _ => abs_one)
  simpa only [a, Matrix.permanent, Int.cast_sum, Int.cast_prod, sum_div, weight, one_mul] using h

private lemma determinant_limit :
    Tendsto (fun n => (d n : ℝ) / (pell (n-1) : ℝ)^n) atTop (nhds 1) := by
  have h := weighted_sum_limit (fun _ σ => (Perm.sign σ : ℝ))
    (fun _ => by simp) (fun _ σ => by exact_mod_cast Perm.sign_abs σ)
  simpa only [d, Matrix.det_apply', Int.cast_sum, Int.cast_mul, Int.cast_prod,
    Int.cast_id, sum_div, weight, mul_div_assoc] using h

theorem ratio_limit : Tendsto (fun n : ℕ => (a n : ℝ) / (d n : ℝ)) atTop (nhds 1) := by
  have h := permanent_limit.div determinant_limit (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hp : (pell (n-1) : ℝ) ≠ 0 := (pell_pos (by omega)).ne'
  exact div_div_div_cancel_right₀ (pow_ne_zero n hp) _ _

end
end OMA.P_oeis_a392132_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a392132_c2.main :=
  OMA.P_oeis_a392132_c2.ratio_limit
