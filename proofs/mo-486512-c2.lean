import OMAStatements.S_mo_486512_c2

open OMA.S_mo_486512_c2 Finset Filter

namespace QuadraticFactors

private lemma prime_ne_sq {p : ℕ} (hp : p.Prime) (a : ℕ) : p ≠ a ^ 2 := by
  intro h
  have ha : p ∣ a := hp.dvd_of_dvd_pow (n := 2) (by rw [← h])
  have hpos : 0 < a := by
    by_contra! hz
    have := hp.pos
    simp [show a = 0 by omega] at h
    omega
  have := Nat.le_of_dvd hpos ha
  nlinarith [hp.two_le]

/- 将边长为 ⌊√p⌋ + 1 的方格映到模 p 的剩余类。碰撞给出
   两个有界坐标，其范数是 p 的一个正倍数。 -/
private lemma small_multiple {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (z : ZMod p) (hz : z ^ 2 + d = 0) :
    ∃ a b k : ℕ, a ^ 2 < p ∧ b ^ 2 < p ∧ 0 < k ∧ k ≤ d ∧
      a ^ 2 + d * b ^ 2 = p * k := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Fin (p.sqrt + 1)
  let f : F × F → ZMod p := fun w => (w.1.val : ZMod p) + z * w.2.val
  have hc : Fintype.card (ZMod p) < Fintype.card (F × F) := by
    simpa only [ZMod.card, F, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt p
  obtain ⟨u, v, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let A : ℤ := (u.1.val : ℤ) - v.1.val
  let B : ℤ := (u.2.val : ℤ) - v.2.val
  have hbound (i j : F) : ((i.val : ℤ) - j.val).natAbs ^ 2 < p := by
    have hi := i.isLt
    have hj := j.isLt
    exact lt_of_le_of_ne (Nat.le_sqrt'.mp (by omega)) (prime_ne_sq hp _).symm
  have ha : A.natAbs ^ 2 < p := hbound _ _
  have hb : B.natAbs ^ 2 < p := hbound _ _
  have heq : (A : ZMod p) + z * (B : ZMod p) = 0 := by
    dsimp [f] at he
    dsimp [A, B]
    push_cast
    linear_combination he
  have hv : p ∣ A.natAbs ^ 2 + d * B.natAbs ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hs (w : ℤ) : (w.natAbs : ZMod p) ^ 2 = (w : ZMod p) ^ 2 := by
      have hs' : (w.natAbs : ℤ) ^ 2 = w ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod p)) hs'
    push_cast
    rw [hs, hs]
    linear_combination ((A : ZMod p) - z * B) * heq + (B : ZMod p) ^ 2 * hz
  have hpos : 0 < A.natAbs ^ 2 + d * B.natAbs ^ 2 := by
    by_contra! h
    have ha0 : A.natAbs = 0 := by nlinarith
    have hb0 : B.natAbs = 0 := by
      by_contra hn
      have : 0 < d * B.natAbs ^ 2 := by positivity
      omega
    apply hne
    dsimp [A] at ha0
    dsimp [B] at hb0
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨k, hk⟩ := hv
  refine ⟨_, _, k, ha, hb, ?_, ?_, hk⟩
  · by_contra! h
    simp only [show k = 0 by omega, mul_zero] at hk
    omega
  · by_contra! h
    nlinarith [Nat.mul_le_mul_left p h, Nat.mul_le_mul_left d hb.le]

private lemma swap_coordinates {p d a b : ℕ} (hd : d.Prime)
    (h : a ^ 2 + d * b ^ 2 = p * d) : Rep d p := by
  have ha : d ∣ a ^ 2 := (Nat.dvd_add_iff_left (dvd_mul_right d (b ^ 2))).mpr
    (by rw [h]; exact dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ := hd.dvd_of_dvd_pow ha
  refine ⟨b, c, mul_left_cancel₀ hd.ne_zero ?_⟩
  nlinarith

private lemma even_norm {a b : ℕ} (h : 2 ∣ a ^ 2 + 7 * b ^ 2) :
    4 ∣ a ^ 2 + 7 * b ^ 2 ∧ (8 ∣ a ^ 2 + 7 * b ^ 2 ∨ (2 ∣ a ∧ 2 ∣ b)) := by
  have aux : ∀ i j : Fin 8, 2 ∣ i.val ^ 2 + 7 * j.val ^ 2 →
      4 ∣ i.val ^ 2 + 7 * j.val ^ 2 ∧
      (8 ∣ i.val ^ 2 + 7 * j.val ^ 2 ∨ (2 ∣ i.val ∧ 2 ∣ j.val)) := by decide
  have ha : a % 8 ≡ a [MOD 8] := Nat.mod_mod _ _
  have hb : b % 8 ≡ b [MOD 8] := Nat.mod_mod _ _
  have he := (ha.pow 2).add ((hb.pow 2).mul_left 7)
  obtain ⟨h4, h8⟩ := aux ⟨a % 8, by omega⟩ ⟨b % 8, by omega⟩
    ((he.dvd_iff (by decide : 2 ∣ 8)).mpr h)
  refine ⟨(he.dvd_iff (by decide : 4 ∣ 8)).mp h4, ?_⟩
  exact h8.imp ((he.dvd_iff (dvd_refl 8)).mp) (fun w =>
    ⟨(ha.dvd_iff (by decide : 2 ∣ 8)).mp w.1, (hb.dvd_iff (by decide : 2 ∣ 8)).mp w.2⟩)

private lemma inert {p a b k : ℕ} (hp : p.Prime) (hk : k.Prime)
    (ha : a ^ 2 < p) (hb : b ^ 2 < p) (h : a ^ 2 + 7 * b ^ 2 = p * k)
    (hi : ∀ i j : ZMod k, i ^ 2 + 7 * j ^ 2 = 0 → i = 0 ∧ j = 0) : False := by
  have hx : k ∣ a ^ 2 + 7 * b ^ 2 := by rw [h]; exact dvd_mul_left _ _
  rw [← ZMod.natCast_eq_zero_iff] at hx
  push_cast at hx
  obtain ⟨h1,h2⟩ := hi a b hx
  rw [ZMod.natCast_eq_zero_iff] at h1 h2
  obtain ⟨c,rfl⟩ := h1
  obtain ⟨e,rfl⟩ := h2
  have hd : k ∣ p := by
    refine ⟨c ^ 2 + 7 * e ^ 2, mul_left_cancel₀ hk.ne_zero ?_⟩
    nlinarith
  have hpk := (hp.dvd_iff_eq hk.ne_one).mp hd
  subst p
  have hc : c = 0 := by
    by_contra! hne
    nlinarith [Nat.mul_le_mul_left k (show 1 ≤ c by omega), hk.two_le]
  have he : e = 0 := by
    by_contra! hne
    nlinarith [Nat.mul_le_mul_left k (show 1 ≤ e by omega), hk.two_le]
  simp [hc, he, hk.ne_zero] at h

private lemma seven {p a b k : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (ha : a ^ 2 < p) (hb : b ^ 2 < p) (hpos : 0 < k) (hk : k ≤ 7)
    (h : a ^ 2 + 7 * b ^ 2 = p * k) : Rep 7 p := by
  have hodd := hp.odd_of_ne_two hne
  by_cases hev : 2 ∣ k
  · have hn := even_norm (a := a) (b := b) (by rw [h]; exact dvd_mul_of_dvd_right hev _)
    rw [h] at hn
    obtain ⟨r, hr⟩ := hodd
    have hf : 4 ∣ k := ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬ 2 ∣ p by omega)).pow_left 2).dvd_of_dvd_mul_left hn.1
    have he : k = 4 := by omega
    subst k
    obtain ⟨⟨c, rfl⟩, ⟨e, rfl⟩⟩ := hn.2.resolve_left (by omega)
    exact ⟨c, e, by nlinarith⟩
  · have hk' : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact ⟨a, b, by omega⟩
    · exact (inert hp (by decide) ha hb h (by decide)).elim
    · exact (inert hp (by decide) ha hb h (by decide)).elim
    · exact swap_coordinates (by decide) h

private lemma good {d : ℕ} (hd : 0 < d) (hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7) :
    FactorProperty d := by
  intro m _ hm x y hxy he p hp hpv
  subst m
  have : Fact p.Prime := ⟨hp⟩
  have hzy : (y : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hy
    have hx := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) d)).mpr hpv)
    exact hp.not_dvd_one (hxy ▸ (Nat.dvd_gcd hx hy) : p ∣ 1)
  have hz : (x / (y : ZMod p)) ^ 2 + d = 0 := by
    rw [← ZMod.natCast_eq_zero_iff] at hpv
    push_cast at hpv
    field_simp
    simpa only [mul_zero, mul_comm] using hpv
  obtain ⟨a,b,k,ha,hb,hpos,hk,h⟩ := small_multiple hp hd _ hz
  by_cases h1 : k = 1
  · exact ⟨a,b, by simpa [h1] using h.symm⟩
  rcases hc with rfl | rfl | rfl | rfl
  · omega
  · have : k = 2 := by omega
    subst k
    exact swap_coordinates Nat.prime_two h
  · have hne : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ x ^ 2 + 7 * y ^ 2 := by
        rw [show x ^ 2 + 7 * y ^ 2 = x ^ 2 + 3 * y ^ 2 + 4 * y ^ 2 by ring]
        exact dvd_add hpv (by omega)
      have h4 := (even_norm h2).1
      apply Nat.squarefree_iff_prime_squarefree.mp hm 2 Nat.prime_two
      omega
    have hk3 : k = 3 := by
      by_contra! h3
      have h2 : k = 2 := by omega
      subst k
      obtain ⟨r,hr⟩ := hp.odd_of_ne_two hne
      have ha7 : a ^ 2 + 7 * b ^ 2 = p * 2 + 4 * b ^ 2 := by linarith
      have h4 := (even_norm (a := a) (b := b) (by omega)).1
      omega
    subst k
    exact swap_coordinates (by decide) h
  · have hne : p ≠ 2 := by
      rintro rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hm 2 Nat.prime_two (even_norm hpv).1
    exact seven hp hne ha hb hpos hk h

/- 以下证明反方向。对奇素数 p，一个无平方因子 d 使得
   X² + d ≡ 0 (mod p²) 至多有两个根，且两根互为相反数。 -/
private lemma roots_ordered {d p x y : ℕ} (hd : Squarefree d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hxy : y ≤ x) (hx : p ^ 2 ∣ x ^ 2 + d) (hy : p ^ 2 ∣ y ^ 2 + d) :
    x ≡ y [MOD p ^ 2] ∨ p ^ 2 ∣ x + y := by
  have hpy : ¬ p ∣ y := by
    intro h
    have hh := (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd h 2)).mpr hy
    exact Nat.squarefree_iff_prime_squarefree.mp hd p hp (by rwa [← sq])
  have hprod := Nat.dvd_sub hx hy
  rw [Nat.add_sub_add_right, Nat.sq_sub_sq] at hprod
  by_cases hsum : p ∣ x + y
  · have hdiff : ¬p ∣ x - y := by
      intro hv
      have h2 := Nat.dvd_sub hsum hv
      rw [show x + y - (x - y) = 2 * y by omega] at h2
      exact hp.not_dvd_mul (fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm)
        hpy h2
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hdiff).pow_left 2).dvd_of_dvd_mul_right hprod)
  · exact Or.inl ((Nat.modEq_iff_dvd' hxy).mpr
      (((hp.coprime_iff_not_dvd.mpr hsum).pow_left 2).dvd_of_dvd_mul_left hprod)).symm

private lemma roots {d p x y : ℕ} (hd : Squarefree d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : p ^ 2 ∣ x ^ 2 + d) (hy : p ^ 2 ∣ y ^ 2 + d) :
    x ≡ y [MOD p ^ 2] ∨ p ^ 2 ∣ x + y := by
  rcases le_total y x with h | h
  · exact roots_ordered hd hp hp2 h hx hy
  · exact (roots_ordered hd hp hp2 h hy hx).imp Nat.ModEq.symm (by rw [add_comm]; exact id)

private lemma class_count {A t N r : ℕ} (hc : r.Coprime A) (s : Finset ℕ)
    (hs : s ⊆ range N)
    (he : ∀ i ∈ s, ∀ j ∈ s, t + A * i ≡ t + A * j [MOD r]) :
    s.card ≤ N / r + 1 := by
  rw [← card_range (N / r + 1)]
  apply card_le_card_of_injOn (fun i : ℕ => i / r)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hi)).le))
  · intro i hi j hj hij
    have hmod : i ≡ j [MOD r] :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' t (he i hi j hj))
    change i / r = j / r at hij
    change i % r = j % r at hmod
    have hh := Nat.mod_add_div i r
    rw [hmod, hij, Nat.mod_add_div] at hh
    exact hh.symm

private lemma bad_count {A t N d p : ℕ} (hd : Squarefree d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hc : p.Coprime A) :
    ((range N).filter (fun n => p ^ 2 ∣ (t + A * n) ^ 2 + d)).card ≤
      2 * (N / p ^ 2 + 1) := by
  let f (n : ℕ) := t + A * n
  let s := (range N).filter (fun n => p ^ 2 ∣ (f n) ^ 2 + d)
  change s.card ≤ _
  by_cases h : s.Nonempty
  · obtain ⟨u, hu⟩ := h
    let s₁ := (range N).filter (fun n => f n ≡ f u [MOD p ^ 2])
    let s₂ := (range N).filter (fun n => p ^ 2 ∣ f n + f u)
    have hsub : s ⊆ s₁ ∪ s₂ := by
      intro n hn
      obtain ⟨hnN, hn'⟩ := mem_filter.mp hn
      rcases roots hd hp hp2 hn' (mem_filter.mp hu).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hnN, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hnN, h2⟩)
    have h₁ : s₁.card ≤ N / p ^ 2 + 1 := by
      apply class_count (t := t) (hc.pow_left 2) _ (filter_subset _ _)
      intro i hi j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have h₂ : s₂.card ≤ N / p ^ 2 + 1 := by
      apply class_count (t := t) (hc.pow_left 2) _ (filter_subset _ _)
      intro i hi j hj
      exact Nat.ModEq.add_right_cancel' (f u) ((mem_filter.mp hi).2.modEq_zero_nat.trans
        (mem_filter.mp hj).2.zero_modEq_nat)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  · simp [not_nonempty_iff_eq_empty.mp h]

/- 单独计入 3；从 4 开始用 1/i² ≤ 1/(i-1) - 1/i，保留整数下取整。 -/
private lemma telescoping (N i : ℕ) (hi : 4 ≤ i) :
    N / i ^ 2 + N / i ≤ N / (i - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [Nat.le_div_iff_mul_le (by omega : 0 < j)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j + 1 by omega)
  nlinarith [Nat.div_mul_le_self N ((j+1) ^ 2),
    Nat.mul_le_mul_right j (Nat.div_mul_le_self N (j+1)),
    Nat.zero_le (N / (j+1) ^ 2 * (j+1))]

private lemma sum_bound (N B : ℕ) (hB : 4 ≤ B) :
    (∑ i ∈ range B, if 3 ≤ i then N / i ^ 2 else 0) + N / (B - 1) ≤
      N / 9 + N / 3 := by
  induction B, hB using Nat.le_induction with
  | base => simp [sum_range_succ, show (3 : ℕ) ^ 2 = 9 by decide]
  | succ i hi ih =>
    rw [sum_range_succ, if_pos (by omega : 3 ≤ i), Nat.succ_sub_one]
    have := telescoping N i hi
    omega

private lemma few_primes (C : ℕ) (hC : 0 < C) :
    ∃ N : ℕ, 4 ≤ N ∧ 18 * (C * N).primeCounting < N := by
  have ht : Tendsto (fun n : ℕ => ((C * n : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp (f := fun n : ℕ => C * n)
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hC) tendsto_id
  have hc := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop (18 * (Real.log 4 + 1) * C))
  obtain ⟨N, hn, hu, hv⟩ := ((eventually_ge_atTop 4).and (hc.and hl)).exists
  refine ⟨N, hn, ?_⟩
  dsimp at hu hv
  rw [Nat.floor_natCast] at hu
  have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < Real.log ↑(C * N : ℕ) := lt_trans (by positivity) hv
  have hr := (le_div_iff₀ hp).mp hu
  have hh : 18 * ((C * N).primeCounting : ℝ) < N := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [Nat.cast_mul] at hr hv ⊢
    nlinarith [mul_lt_mul_of_pos_right hv hn']
  exact_mod_cast hh

private lemma sift_bound {N B : ℕ} (hB : 4 ≤ B) (hπ : 18 * B.primeCounting < N)
    (S : Finset ℕ) (hs : S ⊆ B.primesLE) (hl : ∀ p ∈ S, 3 ≤ p) :
    (∑ p ∈ S, 2 * (N / p ^ 2 + 1)) < N := by
  have hcard : S.card ≤ B.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card hs
  have hsub : S ⊆ range (B + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hs hp)).1)
  have hsum : (∑ p ∈ S, N / p ^ 2) ≤ N / 9 + N / 3 := by
    calc
      _ = ∑ p ∈ S, if 3 ≤ p then N / p ^ 2 else 0 :=
        sum_congr rfl fun p hp => (if_pos (hl p hp)).symm
      _ ≤ ∑ p ∈ range (B + 1), if 3 ≤ p then N / p ^ 2 else 0 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := le_trans (Nat.le_add_right _ _) (sum_bound N (B + 1) (by omega))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

/- 固定 2 与 q 处的条件，筛去其余素数的平方倍数。 -/
private lemma squarefree_value {d q t : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (hq : q.Prime) (ht : q ∣ t ^ 2 + d) (htq : ¬ q ^ 2 ∣ t ^ 2 + d)
    (ht2 : ¬ 4 ∣ t ^ 2 + d) : ∃ x : ℕ, Squarefree (x ^ 2 + d) ∧ q ∣ x ^ 2 + d := by
  let A := 4 * q ^ 2
  let C := t + A + d
  have hC : 0 < C := by unfold C; omega
  obtain ⟨N,hN,hπ⟩ := few_primes C hC
  let B := C * N
  have hB : 4 ≤ B := hN.trans (Nat.le_mul_of_pos_left N hC)
  let S := B.primesLE.filter (fun p => p ≠ 2 ∧ p ≠ q)
  let bad (p : ℕ) := (range N).filter (fun n => p ^ 2 ∣ (t + A * n) ^ 2 + d)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ q :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hsmall : (S.biUnion bad).card < N := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt _ (sift_bound hB hπ S (filter_subset _ _) ?_)
    · apply sum_le_sum
      intro p hp
      obtain ⟨hpp,hp2,hpq⟩ := hS p hp
      have hco : p.Coprime A := by
        have h2 : p.Coprime 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp2
        have hq' : p.Coprime q := (Nat.coprime_primes hpp hq).mpr hpq
        exact (h2.pow_right 2).mul_right (hq'.pow_right 2)
      exact bad_count hs hpp hp2 hco
    · intro p hp
      obtain ⟨hpp,hp2,_⟩ := hS p hp
      have := hpp.two_le
      omega
  obtain ⟨n,hn,hn'⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion bad).card < (range N).card by rwa [card_range])
  let x := t + A * n
  have he : x ^ 2 + d ≡ t ^ 2 + d [MOD A] := by
    have hx : x ≡ t [MOD A] := by
      unfold x
      rw [add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (hx.pow 2).add_right d
  have hA : q ^ 2 ∣ A := dvd_mul_left _ _
  refine ⟨x, Nat.squarefree_iff_prime_squarefree.mpr ?_,
    (he.dvd_iff (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hA)).mpr ht⟩
  intro p hp hpv
  rw [← sq] at hpv
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact ht2 ((he.dvd_iff (show 4 ∣ A from dvd_mul_right _ _)).mp hpv)
  have hpq : p ≠ q := by
    rintro rfl
    exact htq ((he.dvd_iff hA).mp hpv)
  have hpB : p ≤ B := by
    have hle : x + d ≤ B := by
      dsimp [x, B, C]
      have hN' : 0 < N := by omega
      nlinarith [Nat.le_mul_of_pos_right t hN', Nat.le_mul_of_pos_right d hN',
        Nat.mul_le_mul_left A (mem_range.mp hn).le]
    have hsq := Nat.le_of_dvd (show 0 < x ^ 2 + d by omega) hpv
    nlinarith [Nat.pow_le_pow_left hle 2, Nat.le_mul_self d]
  have hpS : p ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpB, hp⟩, hp2, hpq⟩
  exact hn' (mem_biUnion.mpr ⟨p, hpS, mem_filter.mpr ⟨hn, hpv⟩⟩)

/- 小于 d 的素数不可能是该二次型的值。 -/
private lemma lower_bound {d p : ℕ} (hp : p.Prime) (hr : Rep d p) : d ≤ p := by
  obtain ⟨a,b,h⟩ := hr
  have hb : 0 < b := by
    by_contra! hz
    apply prime_ne_sq hp a
    simpa [show b = 0 by omega] using h
  have := Nat.le_mul_of_pos_right d (show 0 < b ^ 2 by positivity)
  omega

private lemma obstruction {d q t : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (H : FactorProperty d) (hq : q.Prime) (hqd : q < d)
    (ht : q ∣ t ^ 2 + d) (htq : ¬ q ^ 2 ∣ t ^ 2 + d) (ht2 : ¬ 4 ∣ t ^ 2 + d) : False := by
  obtain ⟨x,hx,hxq⟩ := squarefree_value hd hs hq ht htq ht2
  have hr := H (x ^ 2 + d) (by omega) hx x 1 (by simp) (by simp) q hq hxq
  exact (Nat.not_le.mpr hqd) (lower_bound hq hr)

/- 对奇素数 q，选两个相差 2q 的偶数。若二者的范数都被 q² 整除，
   则 q 整除 d，与 0 < q < d 且 d 为素数矛盾。 -/
private lemma odd_obstruction {d q a : ℕ} (hd : d.Prime) (hs : Squarefree d)
    (H : FactorProperty d) (hq : q.Prime) (hqd : q < d) (hq2 : q ≠ 2)
    (ha : Odd a) (hroot : q ∣ a ^ 2 + d) : False := by
  have hd2 : d ≠ 2 := by have := hq.two_le; omega
  have hnd : ¬ 2 ∣ d := fun h => hd2 ((hd.dvd_iff_eq (by decide : 2 ≠ 1)).mp h)
  have hqq : ¬ q ∣ d := fun h => (ne_of_gt hqd) ((hd.dvd_iff_eq hq.ne_one).mp h)
  have force (x : ℕ) (hev : 2 ∣ x) (hx : q ∣ x ^ 2 + d) : q ^ 2 ∣ x ^ 2 + d := by
    by_contra h
    apply obstruction hd.pos hs H hq hqd hx h
    intro hf
    have htwo : 2 ∣ x ^ 2 + d := dvd_trans (by decide : 2 ∣ 4) hf
    exact hnd ((Nat.dvd_add_iff_right (dvd_pow hev (by decide : 2 ≠ 0))).mpr htwo)
  let t := a + q
  have ht : 2 ∣ t := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two hq2
    unfold t
    omega
  have htq : q ∣ t ^ 2 + d := by
    rw [show t ^ 2 + d = a ^ 2 + d + q * (2 * a + q) by unfold t; ring]
    exact dvd_add hroot (dvd_mul_right _ _)
  have h1 := force t ht htq
  have he : (t + 2 * q) ^ 2 + d = t ^ 2 + d + q * (4 * (t + q)) := by ring
  have h2 := force (t + 2 * q) (dvd_add ht (dvd_mul_right _ _))
    (by rw [he]; exact dvd_add htq (dvd_mul_right _ _))
  rw [he] at h2
  have h4 := (Nat.dvd_add_iff_right h1).mpr h2
  rw [sq] at h4
  have hc : q.Coprime 4 := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right 2
  have ht' : q ∣ t + q := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hq.pos h4)
  have hqt : q ∣ t := (Nat.dvd_add_iff_left (dvd_refl q)).mpr ht'
  exact hqq ((Nat.dvd_add_iff_right (dvd_pow hqt (by decide : 2 ≠ 0))).mpr htq)

/- 当 d ≡ 3 (mod 4) 且 d > 7 时，在 d+1 和 d+9 中选一个，
   除以 4 或 8 后得到严格介于 1 与 d 之间的奇数。 -/
private lemma odd_factor {d : ℕ} (h : d % 4 = 3) (hd : 7 < d) :
    ∃ a s : ℕ, Odd a ∧ 1 < s ∧ s < d ∧ ¬ 2 ∣ s ∧ s ∣ a ^ 2 + d := by
  by_cases h8 : d % 8 = 3
  · refine ⟨1, (d + 1) / 4, by decide, by omega, by omega, by omega,
      4, ?_⟩
    norm_num
    omega
  by_cases h16 : d % 16 = 7
  · refine ⟨1, (d + 1) / 8, by decide, by omega, by omega, by omega,
      8, ?_⟩
    norm_num
    omega
  · refine ⟨3, (d + 9) / 8, by decide, by omega, by omega, by omega,
      8, ?_⟩
    norm_num
    omega

private lemma necessary {d : ℕ} (hd : 0 < d) (hs : Squarefree d) (H : FactorProperty d) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have hdp := lower_bound hp (H d hd hs 0 1 (by simp) (by simp) p hp hpd)
  have hd' : d.Prime := (le_antisymm hdp (Nat.le_of_dvd hd hpd)).symm ▸ hp
  by_contra! hbad
  obtain ⟨_,h2,h3,h7⟩ := hbad
  obtain ⟨j,hj⟩ := hd'.odd_of_ne_two h2
  by_cases hm : d % 4 = 1
  · have h4 : ¬ 4 ∣ 1 ^ 2 + d := by norm_num; omega
    exact obstruction hd hs H Nat.prime_two (by omega) (t := 1)
      (by norm_num; omega) h4 h4
  obtain ⟨a,s,ha,hlo,hhi,hs2,hfac⟩ := odd_factor (d := d) (by omega) (by omega)
  obtain ⟨q,hq,hqs⟩ := Nat.exists_prime_and_dvd (ne_of_gt hlo)
  have hq2 : q ≠ 2 := by rintro rfl; exact hs2 hqs
  exact odd_obstruction hd' hs H hq (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqs) hhi)
    hq2 ha (dvd_trans hqs hfac)

end QuadraticFactors

theorem OMA.solution : type_of% @OMA.S_mo_486512_c2.main := by
  intro d hd hs
  exact ⟨QuadraticFactors.necessary hd hs, QuadraticFactors.good hd⟩
