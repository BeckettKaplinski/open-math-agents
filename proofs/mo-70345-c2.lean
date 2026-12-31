import OMAStatements.S_mo_70345_c2
open OMA.S_mo_70345_c2

private lemma evenSum (f : ℝ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), f (sample i) = k * (f 1 + f 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have a : sample (2*k) = 1 := if_pos (by omega)
    have b : sample (2*k+1) = 2 := if_neg (by omega)
    rw [a,b, Nat.cast_succ]
    ring

private lemma exactEven (k : ℕ) : exactSS (2*k) = (k : ℝ)/2 := by
  cases k with
  | zero => simp [exactSS]
  | succ k =>
    unfold exactSS
    rw [evenSum (fun x => x) (k+1)]
    dsimp
    rw [evenSum (fun x => (x - _) ^ 2)]
    push_cast
    have h : (↑k + 1 : ℝ) * (1 + 2) / (2 * (↑k + 1)) = 3/2 := by
      field_simp
      ring
    rw [h]
    ring

variable {p : ℕ} {r : ℝ → ℝ}

private lemma monoR (hr : Nearest p r) : Monotone r := by
  intro a b hab
  rcases hab.eq_or_lt with h | h
  · rw [h]
  by_contra! bad
  have ha := (hr a).2 _ (hr b).1
  have hb := (hr b).2 _ (hr a).1
  rw [← sq_le_sq] at ha hb
  nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr h)]

private lemma fixedR (hr : Nearest p r) {x : ℝ} (hx : Binary p x) : r x = x := by
  have h := (hr x).2 _ hx
  simpa [sub_eq_zero] using h

private lemma precision (hp : 2 ≤ p) : (4 : ℝ) ≤ 2^p := by
  exact le_trans (by norm_num : (4 : ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hp)

variable (hp : 2 ≤ p) (hr : Nearest p r)
include hp hr

private lemma fixSmall (m e : ℤ) (hm : |(m : ℝ)| ≤ 4) :
    r ((m : ℝ) * 2^e) = m * 2^e :=
  fixedR hr ⟨m,e,hm.trans (precision hp),rfl⟩

omit hp in
private lemma clip {x a b : ℝ} (ha : r a = a) (hb : r b = b)
    (h : a ≤ x ∧ x ≤ b) : a ≤ r x ∧ r x ≤ b := by
  exact ⟨by simpa only [ha] using monoR hr h.1, by simpa only [hb] using monoR hr h.2⟩

private lemma bounds (n : ℕ) (μ : ℝ) (hm : 0 ≤ μ ∧ μ ≤ 3) :
    0 ≤ correction r n μ ∧ correction r n μ ≤ 4 := by
  have z := fixSmall hp hr 0 0 (by norm_num)
  have o := fixSmall hp hr 1 0 (by norm_num)
  have t := fixSmall hp hr 2 0 (by norm_num)
  have u := fixSmall hp hr (-2) 0 (by norm_num)
  have f := fixSmall hp hr 4 0 (by norm_num)
  norm_num at z o t u f
  have hd := clip hr u t (x := sample n - μ) (by unfold sample; split <;> constructor <;> linarith)
  have hw := clip hr z o (x := (n : ℝ)/(n+1)) (by
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩)
  have hs := clip hr z f (x := r (sample n - μ)^2)
    ⟨sq_nonneg _, by nlinarith [hd.1,hd.2]⟩
  apply clip hr z f
  exact ⟨mul_nonneg hw.1 hs.1, by nlinarith [hw.2, hs.1, hs.2]⟩

private lemma meanBound (n : ℕ) : 0 ≤ (online r n).1 ∧ (online r n).1 ≤ 3 := by
  have z := fixSmall hp hr 0 0 (by norm_num)
  have o := fixSmall hp hr 1 0 (by norm_num)
  have v := fixSmall hp hr (-1) 0 (by norm_num)
  have t := fixSmall hp hr 2 0 (by norm_num)
  have u := fixSmall hp hr (-2) 0 (by norm_num)
  have f := fixSmall hp hr 3 0 (by norm_num)
  norm_num at z o v t u f
  induction n with
  | zero => norm_num [online]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [online, sample, z, o]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hx : 1 ≤ sample n ∧ sample n ≤ 2 := by unfold sample; split <;> norm_num
    let d := r (sample n - (online r n).1)
    have hd : -2 ≤ d ∧ d ≤ 2 := clip hr u t (by constructor <;> linarith [ih.1,ih.2])
    have hq := clip hr v o (x := d / (n + 1 : ℝ))
      ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
       (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    rw [online]
    apply clip hr z f
    change 0 ≤ (online r n).1 + r (d / (n+1 : ℝ)) ∧ _ + r (d / (n+1 : ℝ)) ≤ 3
    constructor
    · by_cases h : 1 ≤ (online r n).1
      · linarith
      have hd0 : 0 ≤ d := z.ge.trans (monoR hr (by linarith))
      exact add_nonneg ih.1 (z.ge.trans (monoR hr (by positivity)))
    · by_cases h : (online r n).1 ≤ 2
      · linarith
      have hd0 : d ≤ 0 := (monoR hr (by linarith)).trans z.le
      have hh : r (d / (n+1 : ℝ)) ≤ 0 :=
        (monoR hr (div_nonpos_of_nonpos_of_nonneg hd0 (by positivity))).trans z.le
      linarith [ih.2]

omit hp in
private lemma cap : r (16 * 2^p + 4) ≤ 16 * 2^p := by
  let B := (16 : ℝ) * 2^p
  have hb : Binary p B := by
    refine ⟨(2:ℤ)^p,4,?_,?_⟩
    · push_cast
      rw [abs_of_pos (by positivity)]
    · unfold B
      push_cast
      norm_num
      ring
  by_contra! h
  change B < r (B + 4) at h
  have hnear := (abs_le.mp (show |r (B+4) - (B+4)| ≤ 4 from
    ((hr (B+4)).2 B hb).trans (by rw [abs_le]; constructor <;> linarith))).2
  obtain ⟨m,e,hm,he⟩ := (hr (B+4)).1
  have pos : 0 < (m : ℝ) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show (0:ℝ) ≤ 2^e by positivity)
    have : 0 < B := by unfold B; positivity
    linarith
  have he' : 5 ≤ e := by
    by_contra! hn
    have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show e ≤ 4 by omega)
    norm_num at hh
    have hw := mul_le_mul (abs_le.mp hm).2 hh (by positivity) (by positivity)
    unfold B at *
    linarith
  let j := m * (2:ℤ)^(e-4).toNat
  have hj : r (B+4) = (j:ℝ) * 16 := by
    unfold j
    push_cast
    rw [he, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
    ring
  have hj' : (2:ℤ)^p < j := by
    have ht : (2:ℝ)^p < j := by unfold B at *; linarith
    exact_mod_cast ht
  have hi : (2:ℝ)^p + 1 ≤ j := by exact_mod_cast (show (2:ℤ)^p + 1 ≤ j by omega)
  unfold B at *
  linarith

private lemma accBound (n : ℕ) : (online r n).2 ≤ 16 * 2^p := by
  induction n with
  | zero => simp [online]
  | succ n ih =>
    rw [online]
    apply le_trans _ (cap hr)
    apply monoR hr
    exact add_le_add ih (bounds hp hr _ _ (meanBound hp hr _)).2

private lemma accMono : Monotone (fun n => (online r n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  have hf : r (online r n).2 = (online r n).2 := by
    apply fixedR hr
    cases n with
    | zero => exact ⟨0,0,by norm_num,by simp [online]⟩
    | succ n => rw [online]; exact (hr _).1
  change (online r n).2 ≤ (online r (n+1)).2
  rw [online]
  exact hf.ge.trans (monoR hr (le_add_of_nonneg_right (bounds hp hr _ _ (meanBound hp hr _)).1))

private lemma lattice (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : ℤ, (online r n).2 * (2:ℝ)^((p:ℤ)+1) = z := by
  have z := fixSmall hp hr 0 0 (by norm_num)
  have o := fixSmall hp hr 1 0 (by norm_num)
  have a := fixSmall hp hr 1 (-1) (by norm_num)
  norm_num at z o a
  have h2 : (online r 2).2 = 1/2 := by
    norm_num [online, sample, correction, z, o, a, one_div]
  have hlo : 1/2 ≤ (online r n).2 := h2.ge.trans (accMono hp hr hn)
  have hf : Binary p (online r n).2 := by
    cases n with
    | zero => omega
    | succ n => rw [online]; exact (hr _).1
  obtain ⟨m,e,hm,he⟩ := hf
  have hex : 0 ≤ e + ((p:ℤ)+1) := by
    by_contra! bad
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show (p:ℤ) + e ≤ -2 by omega)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast] at hpow
    norm_num at hpow
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hm).2 (show (0:ℝ) ≤ 2^e by positivity)]
  refine ⟨m * 2^(e + ((p:ℤ)+1)).toNat, ?_⟩
  push_cast
  rw [he, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    ← zpow_natCast, Int.toNat_of_nonneg hex]

private lemma smallStep (n : ℕ) (hn : 1 ≤ n)
    (hc : correction r n (online r n).1 < 1/32) :
    |r (sample n - (online r n).1)| < 1/4 ∧ |sample n - (online r n).1| < 1/4 := by
  have a := fixSmall hp hr 1 (-1) (by norm_num)
  have b := fixSmall hp hr 1 (-2) (by norm_num)
  have c := fixSmall hp hr (-1) (-2) (by norm_num)
  have d := fixSmall hp hr 1 (-4) (by norm_num)
  have f := fixSmall hp hr 1 (-5) (by norm_num)
  norm_num at a b c d f
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw : 1/2 ≤ r ((n:ℝ)/(n+1)) := by
    apply a.ge.trans
    apply monoR hr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h : |r (sample n - (online r n).1)| < 1/4 := by
    by_contra! he
    have hs : 1/16 ≤ r (r (sample n - (online r n).1)^2) := by
      apply d.ge.trans
      apply monoR hr
      nlinarith [sq_abs (r (sample n - (online r n).1))]
    apply hc.not_ge
    exact f.ge.trans (monoR hr (le_trans (by norm_num : (1:ℝ)/32 ≤ 1/2 * (1/16))
      (mul_le_mul hw hs (by norm_num) (by linarith))))
  refine ⟨h, abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! he
    linarith [(monoR hr he).trans c.le, (abs_lt.mp h).1]
  · by_contra! he
    linarith [b.ge.trans (monoR hr he), (abs_lt.mp h).2]

private lemma frequent (n : ℕ) (hn : 2 ≤ n) :
    ∃ i ∈ Finset.Icc n (n+1), 1/32 ≤ correction r i (online r i).1 := by
  by_cases h : 1/32 ≤ correction r n (online r n).1
  · exact ⟨n,Finset.mem_Icc.mpr (by omega),h⟩
  refine ⟨n+1,Finset.mem_Icc.mpr (by omega),?_⟩
  by_contra! h'
  obtain ⟨hd,hx⟩ := smallStep hp hr n (by omega) (lt_of_not_ge h)
  have hy := (smallStep hp hr (n+1) (by omega) h').2
  have a := fixSmall hp hr 1 (-3) (by norm_num)
  have b := fixSmall hp hr (-1) (-3) (by norm_num)
  norm_num at a b
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  let q := r (r (sample n - (online r n).1) / (n+1 : ℝ))
  have hq : |q| ≤ 1/8 := by
    rw [abs_le]
    exact clip hr b a ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [(abs_lt.mp hd).1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith [(abs_lt.mp hd).2])⟩
  have hm : Binary p (online r n).1 := by
    cases n with
    | zero => omega
    | succ n => rw [online]; exact (hr _).1
  have he := (hr ((online r n).1 + q)).2 _ hm
  rw [show (online r n).1 - ((online r n).1 + q) = -q by ring, abs_neg] at he
  have ht : |(online r (n+1)).1 - ((online r n).1 + q)| ≤ 1/8 := he.trans hq
  have alt : sample n + 1 = sample (n+1) ∨ sample (n+1) + 1 = sample n := by
    unfold sample
    split <;> split <;> first | omega | norm_num
  rcases alt with h₁ | h₁ <;> linarith [abs_le.mp ht, abs_le.mp hq, abs_lt.mp hx, abs_lt.mp hy]

omit hr in
private lemma existsRound : ∃ r, Nearest p r := by
  suffices ∀ x : ℝ, ∃ z, Binary p z ∧ ∀ y, Binary p y → |z-x| ≤ |y-x| by
    choose r h using this
    exact ⟨r,h⟩
  intro x
  by_cases hx : x = 0
  · subst x
    refine ⟨0, ⟨0,0,by norm_num,by norm_num⟩,?_⟩
    intro y _
    simp
  have hx' := abs_pos.mpr hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / |x|) (by norm_num : (1:ℝ) < 2)
  let t := (2:ℝ)^(-(n:ℤ))
  have ht : 0 < t := by unfold t; positivity
  have htx : t < |x| := by
    unfold t
    rw [zpow_neg,zpow_natCast,inv_eq_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hx').mp hn])
  let S := {y : ℝ | Binary p y ∧ |y-x| ≤ |x| - t}
  have hne : S.Nonempty := by
    rcases lt_or_gt_of_ne hx with h|h
    · refine ⟨-t, ⟨-1,-(n:ℤ),by norm_num; linarith [precision hp],by simp [t]⟩,?_⟩
      rw [abs_of_neg h] at htx ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ -t-x)]
      linarith
    · refine ⟨t, ⟨1,-(n:ℤ),by norm_num; linarith [precision hp],by simp [t]⟩,?_⟩
      rw [abs_of_pos h] at htx ⊢
      rw [abs_of_neg (by linarith : t-x < 0)]
      linarith
  let D := (2:ℝ)^((p:ℤ)+n)
  have hD : 0 < D := by unfold D; positivity
  let B := ⌈2 * |x| * D⌉
  have hfin : S.Finite := by
    apply ((Set.finite_Icc (-B) B).image (fun j : ℤ => (j:ℝ)/D)).subset
    rintro y ⟨⟨m,e,hm,he⟩,hy⟩
    have hl : t ≤ |y| := by linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]
    have hu : |y| ≤ 2 * |x| := by linarith [abs_sub_abs_le_abs_sub y x]
    have hex : 0 ≤ e + ((p:ℤ)+n) := by
      by_contra! bad
      have hpow := zpow_lt_zpow_right₀ (by norm_num : (1:ℝ) < 2)
        (show (p:ℤ)+e < -(n:ℤ) by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] at hpow
      rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^e)] at hl
      exact (hl.trans (mul_le_mul_of_nonneg_right hm (by positivity))).not_gt hpow
    let j := m * (2:ℤ)^(e + ((p:ℤ)+n)).toNat
    have hj : y * D = (j:ℝ) := by
      unfold D j
      push_cast
      rw [he,mul_assoc,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        ← zpow_natCast,Int.toNat_of_nonneg hex]
    refine ⟨j, Set.mem_Icc.mpr (abs_le.mp ?_), (div_eq_iff hD.ne').mpr hj.symm⟩
    have hh : |(j:ℝ)| ≤ (B:ℝ) := by
      rw [← hj,abs_mul,abs_of_pos hD]
      exact (mul_le_mul_of_nonneg_right hu hD.le).trans (Int.le_ceil _)
    exact_mod_cast hh
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image S (fun y => |y-x|) hfin hne
  refine ⟨z,hz.1,fun y hy => ?_⟩
  by_cases h : |y-x| ≤ |x| - t
  · exact hmin y ⟨hy,h⟩
  exact hz.2.trans (le_of_not_ge h)

omit hp hr in
theorem OMA.solution : type_of% @OMA.S_mo_70345_c2.main := by
  intro p hp
  refine ⟨existsRound hp, ?_⟩
  intro r hr
  refine ⟨exactEven, ?_⟩
  let F := (2:ℝ)^((p:ℤ)+1)
  have hf : 0 < F := by unfold F; positivity
  let P := fun z : ℤ => ∃ n : ℕ, 2 ≤ n ∧ (online r n).2 * F = z
  have hbd : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨⌊16 * (2:ℝ)^p * F⌋, ?_⟩
    rintro z ⟨n,_,hz⟩
    apply Int.le_floor.mpr
    rw [← hz]
    exact mul_le_mul_of_nonneg_right (accBound hp hr _) hf.le
  obtain ⟨k,hk⟩ := lattice hp hr 2 le_rfl
  obtain ⟨u,⟨N,hN,hu⟩,hmax⟩ := Int.exists_greatest_of_bdd (P := P) hbd ⟨k,2,le_rfl,hk⟩
  refine ⟨N, fun n hn => ⟨?_,frequent hp hr n (hN.trans hn)⟩⟩
  apply le_antisymm _ (accMono hp hr hn)
  obtain ⟨j,hj⟩ := lattice hp hr n (hN.trans hn)
  have hju := hmax j ⟨n,hN.trans hn,hj⟩
  apply le_of_mul_le_mul_right _ hf
  change (online r n).2 * F = (j:ℝ) at hj
  rw [hj,hu]
  exact_mod_cast hju
