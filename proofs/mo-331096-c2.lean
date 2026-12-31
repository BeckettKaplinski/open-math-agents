import OMAStatements.S_mo_331096_c2

namespace OMA.S_mo_331096_c2
open Finset

lemma wire_card (d : ℕ) : Fintype.card (Wire d) = 2 ^ d := by
  induction d with
  | zero => change Fintype.card Unit = _; simp
  | succ d ih =>
    change Fintype.card (Wire d ⊕ Wire d) = _
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

lemma halves {d w : ℕ} (hw : w ≤ 2 ^ (d+1)) :
    (w+1)/2 ≤ 2^d ∧ w/2 ≤ 2^d := by
  rw [pow_succ] at hw
  omega

lemma prefix_card (d w : ℕ) (hw : w ≤ 2^d) : (prefixWord d w).card = w := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero] at hw
    interval_cases w <;> simp [prefixWord]
  | succ d ih =>
    obtain ⟨hl, hr⟩ := halves hw
    rw [prefixWord, card_disjSum, ih _ hl, ih _ hr]
    omega

lemma prefix_mono (d : ℕ) {v w : ℕ} (h : v ≤ w) : prefixWord d v ⊆ prefixWord d w := by
  induction d generalizing v w with
  | zero =>
    simp only [prefixWord]
    split_ifs <;> first | omega | simp
  | succ d ih =>
    rw [prefixWord, prefixWord]
    exact disjSum_mono (ih (by omega)) (ih (by omega))

section Pairs

variable {α : Type} [DecidableEq α]

lemma side_twice (m a b : Finset α) :
    side m (side m a b) (side m b a) = a := by
  ext i
  by_cases hi : i ∈ m <;> simp [side, hi]

lemma side_iff (m a b u v : Finset α) :
    (side m a b = u ∧ side m b a = v) ↔
    (a = side m u v ∧ b = side m v u) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    simp only [side_twice, and_self]
  · rintro ⟨rfl, rfl⟩
    simp only [side_twice, and_self]

lemma profile_card (a b : Finset α) :
    2 * (a ∩ b).card + (singles a b).card = a.card + b.card := by
  have h : a ∩ b ⊆ a ∪ b := inter_subset_left.trans subset_union_left
  rw [singles, card_sdiff_of_subset h]
  have := card_le_card h
  have := card_union_add_card_inter a b
  omega

lemma split_cards {D S A : Finset α} (h : Disjoint D S) (ha : A ⊆ S) :
    (D ∪ (S \ A)).card = D.card + (S.card - A.card) ∧
    (D ∪ A).card = D.card + A.card := by
  rw [card_union_of_disjoint (h.mono_right sdiff_subset),
    card_sdiff_of_subset ha, card_union_of_disjoint (h.mono_right ha)]
  exact ⟨rfl, rfl⟩

/- 每个开关掩码唯一分解成同位线对上的自由掩码和分给右侧的异位线对。
用目标右侧原有的异位线对作对称差即可恢复交换掩码。 -/
lemma masks [Fintype α] (a b : Finset α) (f : Finset α → Finset α → ℕ) :
    (∑ m : Finset α, f (side m a b) (side m b a)) =
    2 ^ (Fintype.card α - (singles a b).card) *
      ∑ A ∈ (singles a b).powerset,
        f ((a ∩ b) ∪ (singles a b \ A)) ((a ∩ b) ∪ A) := by
  let D := a ∩ b
  let S := singles a b
  let T := (univ \ S).powerset ×ˢ S.powerset
  have he : (∑ p ∈ T, f (D ∪ (S \ p.2)) (D ∪ p.2)) =
      ∑ m : Finset α, f (side m a b) (side m b a) := by
    refine sum_bij' (fun p _ => p.1 ∪ singles p.2 (b \ a))
      (fun m _ => (m \ S, side m b a \ D)) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro m _
      simp only [T, mem_product, mem_powerset]
      constructor
      · intro i hi
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
      · intro i hi
        simp only [S, D, singles, side, mem_union, mem_sdiff, mem_inter] at hi ⊢
        grind
    · rintro ⟨r, A⟩ hp
      simp only [T, mem_product, mem_powerset] at hp
      apply Prod.ext <;> ext i <;>
        have h₁ := @hp.1 i <;> have h₂ := @hp.2 i <;>
        simp only [S, D, singles, side, mem_union, mem_sdiff, mem_inter, mem_univ] at h₁ h₂ ⊢ <;>
        grind
    · intro m _
      ext i
      simp only [S, D, singles, side, mem_union, mem_sdiff, mem_inter]
      grind
    · rintro ⟨r, A⟩ hp
      simp only [T, mem_product, mem_powerset] at hp
      congr 1 <;> ext i <;>
        have h₁ := @hp.1 i <;> have h₂ := @hp.2 i <;>
        simp only [S, D, singles, side, mem_union, mem_sdiff, mem_inter, mem_univ] at h₁ h₂ ⊢ <;>
        grind
  rw [← he]
  unfold T
  rw [sum_product]
  dsimp only
  rw [sum_const, smul_eq_mul, card_powerset,
    card_sdiff_of_subset (subset_univ _), card_univ]

end Pairs

lemma count_step (d w : ℕ) (a b : Word d) :
    multiplicity (d+1) w (a.disjSum b) =
    2 ^ (2 ^ d - (singles a b).card) *
      ∑ A ∈ (singles a b).powerset,
        multiplicity d ((w+1)/2) ((a ∩ b) ∪ (singles a b \ A)) *
        multiplicity d (w/2) ((a ∩ b) ∪ A) := by
  rw [← wire_card d, ← masks a b (fun u v =>
    multiplicity d ((w+1)/2) u * multiplicity d (w/2) v)]
  change (∑ c : Word d × Settings d × Settings d,
    if run (d+1) c (prefixWord (d+1) w) = a.disjSum b then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, multiplicity, multiplicity, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [prefixWord, run, toLeft_disjSum, toRight_disjSum, disjSum_inj, side_iff]
  simp [ite_and, mul_ite]
  split_ifs <;> rfl

lemma decomp (d : ℕ) (y : Word (d+1)) :
    ∃ a b : Word d, y = a.disjSum b :=
  ⟨toLeft y, toRight y, toLeft_disjSum_toRight.symm⟩

lemma score_step (d : ℕ) (a b : Word d) :
    score (d+1) (a.disjSum b) =
      splitCount d (score d) (a ∩ b) (singles a b) := by
  simp only [score, toLeft_disjSum, toRight_disjSum]

lemma count_formula (d w : ℕ) (hw : w ≤ 2^d) (y : Word d) :
    multiplicity d w y = if y.card = w then score d y else 0 := by
  induction d generalizing w with
  | zero =>
    have he : prefixWord 0 w = y ↔ y.card = w := by
      constructor
      · rintro rfl
        exact prefix_card 0 w hw
      · intro hy
        have hp := prefix_card 0 w hw
        rw [pow_zero] at hw
        rcases Nat.eq_zero_or_pos w with h|h
        · rw [h] at hy hp
          rw [h, card_eq_zero.mp hp, card_eq_zero.mp hy]
        · have hu : (univ : Word 0).card = 1 := by rw [card_univ, wire_card, pow_zero]
          exact (eq_of_subset_of_card_le (subset_univ _) (by omega : (univ : Word 0).card ≤ (prefixWord 0 w).card)).trans
            (eq_of_subset_of_card_le (subset_univ _) (by omega : (univ : Word 0).card ≤ y.card)).symm
    unfold multiplicity
    change (∑ _ : Unit, if prefixWord 0 w = y then 1 else 0) = _
    simp only [Fintype.sum_unique, he, score]
  | succ d ih =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    obtain ⟨hl, hr⟩ := halves hw
    have hc := profile_card a b
    rw [count_step, score_step, card_disjSum, splitCount, powersetCard_eq_filter, sum_filter]
    by_cases h : a.card + b.card = w
    · rw [if_pos h]
      congr 1
      refine sum_congr rfl fun A hA => ?_
      obtain ⟨hu,hv⟩ := split_cards (D := a ∩ b) (S := singles a b)
        disjoint_sdiff (mem_powerset.mp hA)
      rw [ih _ hl, ih _ hr, hu, hv]
      by_cases ha : A.card = (singles a b).card / 2
      · rw [if_pos ha, if_pos (by omega), if_pos (by omega)]
      · rw [if_neg ha, if_neg (by omega : (a ∩ b).card + A.card ≠ w / 2), mul_zero]
    · rw [if_neg h, sum_eq_zero, mul_zero]
      intro A hA
      have hs := mem_powerset.mp hA
      have hle := card_le_card hs
      obtain ⟨hu,hv⟩ := split_cards (D := a ∩ b) (S := singles a b) disjoint_sdiff hs
      rw [ih _ hl, ih _ hr, hu, hv]
      split_ifs <;> omega

/- 异位线对数每增加一，中心二项式系数至多翻倍，而自由开关数减少一。 -/
lemma middle_step (s : ℕ) :
    (s+1).choose ((s+1)/2) ≤ 2 * s.choose (s/2) := by
  rw [two_mul]
  cases (s+1)/2 with
  | zero =>
    rw [Nat.choose_zero_right]
    have h := Nat.choose_le_middle 0 s
    rw [Nat.choose_zero_right] at h
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact Nat.add_le_add (Nat.choose_le_middle k s) (Nat.choose_le_middle (k+1) s)

lemma factor_anti {n s t : ℕ} (h : s ≤ t) (ht : t ≤ n) :
    2 ^ (n-t) * t.choose (t/2) ≤ 2 ^ (n-s) * s.choose (s/2) := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih =>
    calc
      _ ≤ 2 ^ (n-(t+1)) * (2 * t.choose (t/2)) :=
        Nat.mul_le_mul_left _ (middle_step t)
      _ = 2 ^ (n-t) * t.choose (t/2) := by
        rw [← mul_assoc, ← pow_succ, show n-(t+1)+1 = n-t by omega]
      _ ≤ _ := ih (by omega)

lemma lower_pos (d w : ℕ) : 0 < lower d w := by
  induction d generalizing w with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [lower]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))
      (Nat.mul_pos (ih _) (ih _))

lemma split_upper (d w : ℕ) (D S : Word d)
    (hd : Disjoint D S) (hw : 2 * D.card + S.card = w)
    (ih : ∀ z : Word d, score d z ≤ 2 ^ peakExp d z.card) :
    splitCount d (score d) D S ≤ 2 ^ (2^d - S.card) * S.card.choose (S.card/2) *
      (2 ^ peakExp d ((w+1)/2) * 2 ^ peakExp d (w/2)) := by
  rw [splitCount, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← card_powersetCard (S.card/2) S, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro A hA
  obtain ⟨ha,he⟩ := mem_powersetCard.mp hA
  obtain ⟨hu,hv⟩ := split_cards hd ha
  have h := Nat.mul_le_mul (ih (D ∪ (S \ A))) (ih (D ∪ A))
  rw [show (D ∪ (S \ A)).card = (w+1)/2 by omega,
    show (D ∪ A).card = w/2 by omega] at h
  exact h

lemma score_bounds (d w : ℕ) (y : Word d) (hy : y.card = w) :
    lower d w ≤ score d y ∧ score d y ≤ 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [score, lower, peakExp]
  | succ d ih =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    rw [card_disjSum] at hy
    let D := a ∩ b
    let S := singles a b
    let t := min w (2^(d+1) - w)
    let L := (w+1)/2
    let R := w/2
    have hw : 2 * D.card + S.card = w := (profile_card a b).trans hy
    have hd : Disjoint D S := disjoint_sdiff
    have hn : D.card + S.card ≤ 2^d := by
      rw [← card_union_of_disjoint hd, ← wire_card d]
      exact card_le_univ _
    have hlo : w % 2 ≤ S.card := by omega
    have hhi : S.card ≤ t := by unfold t; rw [pow_succ]; omega
    have ht : t ≤ 2 ^ d := by unfold t; rw [pow_succ]; omega
    let P := S.powersetCard (S.card / 2)
    let f := fun A : Word d => score d (D ∪ (S \ A)) * score d (D ∪ A)
    have hb (A : Word d) (hA : A ∈ P) :
        lower d L * lower d R ≤ f A := by
      obtain ⟨ha,he⟩ := mem_powersetCard.mp hA
      obtain ⟨hu,hv⟩ := split_cards hd ha
      have h₁ := ih L (D ∪ (S \ A)) (by unfold L; omega)
      have h₂ := ih R (D ∪ A) (by unfold R; omega)
      exact Nat.mul_le_mul h₁.1 h₂.1
    have hc : P.card = S.card.choose (S.card/2) := card_powersetCard _ _
    rw [score_step, peakExp, pow_add, pow_add, lower]
    constructor
    · have hsum := card_nsmul_le_sum P f (lower d L * lower d R) hb
      rw [smul_eq_mul, hc] at hsum
      calc
        _ ≤ 2 ^ (2^d-S.card) * S.card.choose (S.card/2) * (lower d L * lower d R) :=
          Nat.mul_le_mul_right _ (factor_anti hhi ht)
        _ = 2 ^ (2^d-S.card) * (S.card.choose (S.card/2) * (lower d L * lower d R)) :=
          mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ hsum
    · have hfac := factor_anti hlo (hhi.trans ht)
      rw [show w%2/2 = 0 by omega, Nat.choose_zero_right, mul_one] at hfac
      apply (split_upper d w D S hd hw (fun z => (ih _ z rfl).2)).trans
      rw [mul_assoc (2 ^ (2^d - w%2))]
      exact Nat.mul_le_mul_right _ hfac

/- 前缀的两个子字互相嵌套，只有零个或一个异位线对，分配唯一。 -/
lemma prefix_peak (d w : ℕ) (hw : w ≤ 2^d) :
    score d (prefixWord d w) = 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [score, peakExp]
  | succ d ih =>
    obtain ⟨hl,hr⟩ := halves hw
    have h : prefixWord d (w/2) ⊆ prefixWord d ((w+1)/2) := prefix_mono d (by omega)
    have hs : (prefixWord d ((w+1)/2) \ prefixWord d (w/2)).card = w%2 := by
      rw [card_sdiff_of_subset h, prefix_card _ _ hl, prefix_card _ _ hr]
      omega
    rw [prefixWord, score_step, singles, union_eq_left.mpr h, inter_eq_right.mpr h,
      splitCount, hs, show w%2/2 = 0 by omega, powersetCard_zero, sum_singleton,
      sdiff_empty, union_sdiff_of_subset h, union_empty, ih _ hl, ih _ hr, peakExp,
      pow_add, pow_add, mul_assoc]

/- 把前缀中的一对 11 和一对 00 改成两对 10。
偶重量时末层的计数因子至多为峰值因子的 1/2，奇重量时至多为 3/4。 -/
lemma gap_factor (n s p : ℕ) (hs : s = p+2) (hp : p ≤ 1) (hn : s ≤ n) :
    4 * (2^(n-s) * s.choose (s/2)) = (2+p) * 2^(n-p) := by
  have h : 4 * s.choose (s/2) = (2+p) * 2^2 := by
    subst s
    interval_cases p <;> decide
  rw [show n-p = n-s+2 by omega, pow_add]
  calc
    _ = 2^(n-s) * (4 * s.choose (s/2)) := by ring
    _ = _ := by rw [h]; ring

lemma gap_witness (d w : ℕ) (hw : 2 ≤ w) (hn : w+2 ≤ 2^d) :
    ∃ y : Word d, y.card = w ∧ 4 * score d y ≤ (2+w%2) * 2 ^ peakExp d w := by
  cases d with
  | zero => rw [pow_zero] at hn; omega
  | succ d =>
    rw [pow_succ] at hn
    let a := prefixWord d ((w+1)/2+1)
    let b := prefixWord d (w/2-1)
    have ha : a.card = (w+1)/2+1 := prefix_card _ _ (by omega)
    have hb : b.card = w/2-1 := prefix_card _ _ (by omega)
    have h : b ⊆ a := prefix_mono d (by omega)
    have hs : (a \ b).card = w%2+2 := by rw [card_sdiff_of_subset h]; omega
    have hu := split_upper d w b (a \ b) disjoint_sdiff (by omega)
      (fun z => (score_bounds d _ z rfl).2)
    refine ⟨a.disjSum b, by rw [card_disjSum]; omega, ?_⟩
    rw [score_step, singles, union_eq_left.mpr h, inter_eq_right.mpr h]
    apply (Nat.mul_le_mul_left 4 hu).trans
    have hf := gap_factor (2^d) (a \ b).card (w%2) hs (by omega) (by omega)
    rw [← mul_assoc, hf, peakExp, pow_add, pow_add]
    exact le_of_eq (by ring)

/- 重量至多一时上下界一致，因此重量二时上面的例子也达到下界。 -/
lemma thin (d w : ℕ) (hw : w ≤ 1) : lower d w = 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [lower, peakExp]
  | succ d ih =>
    have hn : 1 ≤ 2^d := Nat.one_le_two_pow
    have ht : min w (2^(d+1) - w) = w := by rw [pow_succ]; omega
    rw [peakExp, pow_add, pow_add, lower]
    rw [ht, show w%2 = w by omega, show w/2 = 0 by omega, Nat.choose_zero_right,
      mul_one, ih _ (by omega), ih _ (by omega), mul_assoc]

lemma two_lower (d : ℕ) (hn : 4 ≤ 2^d) : 2 * lower d 2 = 2 ^ peakExp d 2 := by
  cases d with
  | zero => rw [pow_zero] at hn; omega
  | succ d =>
    have ht : min 2 (2^(d+1) - 2) = 2 := by omega
    rw [pow_succ] at hn
    rw [peakExp, pow_add, pow_add, lower]
    rw [ht, thin d 1 le_rfl]
    have he : 2 * (2 ^ (2^d-2) * Nat.choose 2 (2/2)) = 2 ^ (2^d-2%2) := by
      rw [show 2^d-2%2 = 2^d-2+2 by omega, pow_add, show Nat.choose 2 (2/2) = 2 by decide]
      ring
    rw [← mul_assoc, he, mul_assoc]

lemma profile_mem (d w : ℕ) (y : Word d) (hy : y.card = w) :
    score d y ∈ profileValues d w := by
  cases d with
  | zero => simp [score, profileValues]
  | succ d =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    rw [card_disjSum] at hy
    rw [profileValues, score_step]
    refine mem_biUnion.mpr ⟨a ∩ b, mem_univ _, mem_image.mpr ⟨singles a b, ?_, rfl⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, (profile_card a b).trans hy⟩
    exact subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff.symm⟩

/- 每个压缩状态都有一个具体输出，可把其中所有的异位线对朝左摆放。 -/
lemma profile_realized (d w m : ℕ) (hw : w ≤ 2^d) (hm : m ∈ profileValues d w) :
    ∃ y : Word d, y.card = w ∧ score d y = m := by
  cases d with
  | zero =>
    refine ⟨prefixWord 0 w, prefix_card _ _ hw, ?_⟩
    rw [profileValues, mem_singleton] at hm
    exact hm.symm
  | succ d =>
    rw [profileValues] at hm
    obtain ⟨D, _, hD⟩ := mem_biUnion.mp hm
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hD
    obtain ⟨hp, hc⟩ := mem_filter.mp hS
    have hd : Disjoint D S := (subset_sdiff.mp (mem_powerset.mp hp)).2.symm
    have h : D ⊆ D ∪ S := subset_union_left
    refine ⟨(D ∪ S).disjSum D, ?_, ?_⟩
    · rw [card_disjSum, card_union_of_disjoint hd]
      omega
    · have he : (D ∪ S) \ D = S := by
        ext i
        have hi := @disjoint_left.mp hd i
        simp only [mem_sdiff, mem_union]
        grind
      rw [score_step, singles, union_eq_left.mpr h, inter_eq_right.mpr h, he]

end OMA.S_mo_331096_c2

open OMA.S_mo_331096_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_331096_c2.main := by
  intro d w hw
  have hc := prefix_card d w hw
  have he (y : Word d) (hy : y.card = w) : multiplicity d w y = score d y := by
    rw [count_formula d w hw, if_pos hy]
  refine ⟨count_formula d w hw, hc, (he _ hc).trans (prefix_peak _ _ hw), ?_⟩
  have hn : (profileValues d w).Nonempty := ⟨_, profile_mem d w _ hc⟩
  let m := (profileValues d w).min' hn
  obtain ⟨z,hz,hzm⟩ := profile_realized d w m hw (min'_mem _ hn)
  have hl := (score_bounds d w z hz).1.trans_eq hzm
  have hm (y : Word d) (hy : y.card = w) : m ≤ score d y :=
    min'_le _ _ (profile_mem d w y hy)
  have hg (hw' : 2 ≤ w) (hn' : w+2 ≤ 2^d) : 4*m ≤ (2+w%2) * 2 ^ peakExp d w := by
    obtain ⟨y,hy,hu⟩ := gap_witness d w hw' hn'
    exact (Nat.mul_le_mul_left _ (hm y hy)).trans hu
  refine ⟨m, (coe_min' hn).symm, ⟨z, hz, (he z hz).trans hzm⟩, lower_pos d w,
    hl, hg, ?_, ?_⟩
  · intro hw' hn'
    rw [hw'] at hl hg ⊢
    have hu := hg le_rfl hn'
    have hh := two_lower d hn'
    omega
  · intro y hy
    rw [he y hy]
    exact ⟨hm y hy, (score_bounds d w y hy).2⟩
