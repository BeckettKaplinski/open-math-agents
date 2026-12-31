import OMAStatements.S_mo_221702_c2

open OMA.S_mo_221702_c2

namespace OMA.P_mo_221702_c2

lemma orderOf_pos_and_lt {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    0 < orderOf x ∧ orderOf x < p := by
  have hp : p.Prime := Fact.out
  have hdvd : orderOf x ∣ p - 1 := by
    refine orderOf_dvd_of_pow_eq_one ?_
    exact ZMod.pow_card_sub_one_eq_one hx
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (Nat.sub_pos_of_lt hp.one_lt)
  have hle : orderOf x ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
  exact ⟨hpos, lt_of_le_of_lt hle (Nat.sub_lt hp.pos Nat.one_pos)⟩

lemma zmod_val_neg_one (p : ℕ) [Fact p.Prime] : (-1 : ZMod p).val = p - 1 := by
  have hp : p.Prime := Fact.out
  have h : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hp.pos, ZMod.natCast_self]
    ring
  rw [h, ZMod.val_natCast_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]

lemma zpow_mem_valueSet {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) (m : ℤ) :
    (x ^ m + x ^ (-m)).val ∈ valueSet p x := by
  have ⟨hg_pos, hg_lt⟩ := orderOf_pos_and_lt hx
  have hg_ne : (orderOf x : ℤ) ≠ 0 := by omega
  let r : ℕ := (m % (orderOf x : ℤ)).toNat
  have hr_mod : (r : ℤ) = m % (orderOf x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m hg_ne)
  have hr_lt_g : r < orderOf x := by
    have hlt : m % (orderOf x : ℤ) < (orderOf x : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega
  have hr_lt_p : r < p := lt_trans hr_lt_g hg_lt
  have hx_pow : x ^ m = x ^ r := by
    have hdiv : m = (orderOf x : ℤ) * (m / (orderOf x : ℤ)) + (r : ℤ) := by
      rw [hr_mod]
      exact (Int.mul_ediv_add_emod m (orderOf x : ℤ)).symm
    rw [hdiv, zpow_add₀ hx, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
      zpow_natCast]
  have hx_inv : x ^ (-m) = x⁻¹ ^ r := by
    rw [zpow_neg, hx_pow, inv_pow]
  rw [valueSet, Finset.mem_image]
  refine ⟨r, Finset.mem_range.mpr hr_lt_p, ?_⟩
  rw [hx_pow, hx_inv]

lemma mem_valueSet_iff_exists_nat {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) {k : ℕ} :
    k ∈ valueSet p x ↔ ∃ n < orderOf x, (x ^ n + x⁻¹ ^ n).val = k := by
  have ⟨hg_pos, hg_lt⟩ := orderOf_pos_and_lt hx
  constructor
  · intro hk
    rw [valueSet, Finset.mem_image] at hk
    rcases hk with ⟨n, _, rfl⟩
    refine ⟨n % orderOf x, Nat.mod_lt n hg_pos, ?_⟩
    have h1 : x ^ n = x ^ (n % orderOf x) := by
      conv_lhs => rw [← Nat.div_add_mod n (orderOf x)]
      rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have h2 : x⁻¹ ^ n = x⁻¹ ^ (n % orderOf x) := by
      rw [inv_pow, inv_pow, h1]
    rw [h1, h2]
  · rintro ⟨n, hn, rfl⟩
    rw [valueSet, Finset.mem_image]
    exact ⟨n, Finset.mem_range.mpr (lt_trans hn hg_lt), rfl⟩

lemma exists_pow_of_pow_orderOf_eq_one {p : ℕ} [Fact p.Prime] {x u : ZMod p}
    (hx : x ≠ 0) (hu : u ^ orderOf x = 1) :
    ∃ n < orderOf x, x ^ n = u := by
  let g := orderOf x
  have ⟨hg_pos, _⟩ := orderOf_pos_and_lt hx
  let S : Finset (ZMod p) := (Finset.range g).image (fun n => x ^ n)
  have hcard : S.card = g := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range g
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : x ^ (b - a) = 1 := by
          have : x ^ a * x ^ (b - a) = x ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hab]
          exact mul_left_cancel₀ (pow_ne_zero a hx) this
        have hdvd : g ∣ b - a := orderOf_dvd_of_pow_eq_one hsub
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        omega
      · have hsub : x ^ (a - b) = 1 := by
          have : x ^ b * x ^ (a - b) = x ^ b * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hab]
          exact mul_left_cancel₀ (pow_ne_zero b hx) this
        have hdvd : g ∣ a - b := orderOf_dvd_of_pow_eq_one hsub
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
        omega
  let f : Polynomial (ZMod p) := Polynomial.X ^ g - 1
  have hf_ne : f ≠ 0 := by
    intro hf
    have hdeg := Polynomial.natDegree_X_pow_sub_C (n := g) (r := (1 : ZMod p))
    have : f.natDegree = 0 := by rw [hf, Polynomial.natDegree_zero]
    rw [show f = Polynomial.X ^ g - Polynomial.C 1 by simp [f]] at this
    rw [hdeg] at this
    omega
  have hS_sub : ∀ y ∈ S, Polynomial.IsRoot f y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
  have hu_root : Polynomial.IsRoot f u := by
    simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [hu, sub_self]
  have hu_mem : u ∈ S := by
    by_contra hu_not
    have hsub : insert u S ⊆ f.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hu_root
      · exact hS_sub y hyS
    have hle1 : (insert u S).card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
    have hle3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
    have hdeg : f.natDegree = g := by
      rw [show f = Polynomial.X ^ g - Polynomial.C 1 by simp [f]]
      exact Polynomial.natDegree_X_pow_sub_C
    rw [Finset.card_insert_of_notMem hu_not, hcard] at hle1
    omega
  rcases Finset.mem_image.mp hu_mem with ⟨n, hn, hxn⟩
  exact ⟨n, Finset.mem_range.mp hn, hxn⟩

lemma mem_valueSet_iff_quad {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {x a : ZMod p} (hx : x ≠ 0) :
    a.val ∈ valueSet p x ↔
      ∃ s : ZMod p, s ^ 2 = a ^ 2 - 4 ∧
        (((a + s) / 2) ^ orderOf x = 1 ∨ ((a - s) / 2) ^ orderOf x = 1) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  constructor
  · intro ha
    rcases (mem_valueSet_iff_exists_nat hx).mp ha with ⟨n, _, hn⟩
    have ha_eq : x ^ n + x⁻¹ ^ n = a := ZMod.val_injective p hn
    refine ⟨x ^ n - x⁻¹ ^ n, ?_, Or.inl ?_⟩
    · have hprod : x ^ n * x⁻¹ ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
      rw [← ha_eq]
      ring_nf
      linear_combination -4 * hprod
    · have havg : (a + (x ^ n - x⁻¹ ^ n)) / 2 = x ^ n := by
        rw [← ha_eq]
        field_simp [h2_ne]
        ring
      rw [havg, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  · rintro ⟨s, hs, hpow | hpow⟩
    · rcases exists_pow_of_pow_orderOf_eq_one hx hpow with ⟨n, hn, hxn⟩
      refine (mem_valueSet_iff_exists_nat hx).mpr ⟨n, hn, ?_⟩
      have hprod : ((a + s) / 2) * ((a - s) / 2) = 1 := by
        field_simp [h2_ne]
        linear_combination -hs
      have hinv : x⁻¹ ^ n = (a - s) / 2 := by
        rw [inv_pow, hxn]
        exact inv_eq_of_mul_eq_one_right hprod
      have hsum : x ^ n + x⁻¹ ^ n = a := by
        rw [hxn, hinv]
        field_simp [h2_ne]
        ring
      rw [hsum]
    · rcases exists_pow_of_pow_orderOf_eq_one hx hpow with ⟨n, hn, hxn⟩
      refine (mem_valueSet_iff_exists_nat hx).mpr ⟨n, hn, ?_⟩
      have hprod : ((a - s) / 2) * ((a + s) / 2) = 1 := by
        field_simp [h2_ne]
        linear_combination -hs
      have hinv : x⁻¹ ^ n = (a + s) / 2 := by
        rw [inv_pow, hxn]
        exact inv_eq_of_mul_eq_one_right hprod
      have hsum : x ^ n + x⁻¹ ^ n = a := by
        rw [hxn, hinv]
        field_simp [h2_ne]
        ring
      rw [hsum]

lemma valueSet_nonempty {p : ℕ} [Fact p.Prime] (x : ZMod p) : (valueSet p x).Nonempty := by
  have hp : p.Prime := Fact.out
  exact ⟨(x ^ 0 + x⁻¹ ^ 0).val, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩⟩

lemma fp_le_sub_one {p : ℕ} [Fact p.Prime] (x : ZMod p) : fp p x ≤ p - 1 := by
  rw [fp, Finset.sup_le_iff]
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
  have hlt : (x ^ n + x⁻¹ ^ n).val < p := ZMod.val_lt _
  dsimp only [id]
  omega

lemma fp_eq_iff_mem {p : ℕ} [Fact p.Prime] (x : ZMod p) {m : ℕ}
    (hle : ∀ k ∈ valueSet p x, k ≤ m) :
    fp p x = m ↔ m ∈ valueSet p x := by
  constructor
  · intro hfp
    rcases Finset.exists_mem_eq_sup (valueSet p x) (valueSet_nonempty x) id with ⟨k, hk, hkeq⟩
    have : k = m := by
      have h1 : (valueSet p x).sup id = id k := hkeq
      dsimp only [id] at h1
      rw [← hfp]
      exact h1.symm
    exact this ▸ hk
  · intro hm
    apply le_antisymm
    · rw [fp, Finset.sup_le_iff]
      exact hle
    · exact Finset.le_sup (f := id) hm

lemma fp_eq_pred_iff_dvd_three {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {x : ZMod p} (hx : x ≠ 0) :
    fp p x = p - 1 ↔ 3 ∣ orderOf x := by
  have hle : ∀ k ∈ valueSet p x, k ≤ p - 1 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
    have := ZMod.val_lt (x ^ n + x⁻¹ ^ n)
    omega
  rw [fp_eq_iff_mem x hle]
  constructor
  · intro hmem
    rcases (mem_valueSet_iff_exists_nat hx).mp hmem with ⟨n, _, hn⟩
    have hneg1 : x ^ n + x⁻¹ ^ n = -1 := by
      apply ZMod.val_injective p
      rw [hn, zmod_val_neg_one p]
    have hquad : (x ^ n) ^ 2 + x ^ n + 1 = 0 := by
      have := congr_arg (fun z => z * x ^ n) hneg1
      simp only [add_mul, neg_one_mul] at this
      have hmul : x⁻¹ ^ n * x ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
      rw [hmul] at this
      linear_combination this
    have hcube : (x ^ n) ^ 3 = 1 := by
      linear_combination (x ^ n - 1) * hquad
    have hne1 : x ^ n ≠ 1 := by
      intro h1
      rw [h1] at hquad
      have h3 : (3 : ZMod p) = 0 := by linear_combination hquad
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hord3 : orderOf (x ^ n) = 3 := by
      have hdvd3 : orderOf (x ^ n) ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
      have hne_ord1 : orderOf (x ^ n) ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
      have hpos := Nat.pos_of_dvd_of_pos hdvd3 (by norm_num)
      have hle3 := Nat.le_of_dvd (by norm_num) hdvd3
      interval_cases h : orderOf (x ^ n)
      · contradiction
      · norm_num at hdvd3
      · rfl
    have hpow_g : (x ^ n) ^ orderOf x = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [← hord3]
    exact orderOf_dvd_of_pow_eq_one hpow_g
  · rintro ⟨q, hq⟩
    have ⟨hg_pos, _⟩ := orderOf_pos_and_lt hx
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_lt : q < orderOf x := by omega
    refine (mem_valueSet_iff_exists_nat hx).mpr ⟨q, hq_lt, ?_⟩
    have hcube : (x ^ q) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, ← hq, pow_orderOf_eq_one]
    have hne1 : x ^ q ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd hq_pos hdvd
      omega
    have hquad : (x ^ q) ^ 2 + x ^ q + 1 = 0 := by
      have hfac : (x ^ q - 1) * ((x ^ q) ^ 2 + x ^ q + 1) = 0 := by
        linear_combination hcube
      rcases mul_eq_zero.mp hfac with h | h
      · exfalso; exact hne1 (sub_eq_zero.mp h)
      · exact h
    have hinv : x⁻¹ ^ q = (x ^ q) ^ 2 := by
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_right (by linear_combination hcube)
    have hsum : x ^ q + x⁻¹ ^ q = -1 := by
      rw [hinv]
      linear_combination hquad
    rw [hsum, zmod_val_neg_one p]

lemma fp_eq_sub_two_of_even_not_dvd_three {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {x : ZMod p} (hx : x ≠ 0) (h2 : 2 ∣ orderOf x) (h3 : ¬ 3 ∣ orderOf x) :
    fp p x = p - 2 := by
  have hne_pred : fp p x ≠ p - 1 := by
    intro h
    exact h3 ((fp_eq_pred_iff_dvd_three hp5 hx).mp h)
  have hle_pred : fp p x ≤ p - 1 := fp_le_sub_one x
  have hle : ∀ k ∈ valueSet p x, k ≤ p - 2 := by
    intro k hk
    have hk_le : k ≤ fp p x := Finset.le_sup (f := id) hk
    omega
  rw [fp_eq_iff_mem x hle]
  rcases h2 with ⟨q, hq⟩
  have ⟨hg_pos, _⟩ := orderOf_pos_and_lt hx
  have hq_pos : 0 < q := by omega
  have hq_lt : q < orderOf x := by omega
  refine (mem_valueSet_iff_exists_nat hx).mpr ⟨q, hq_lt, ?_⟩
  have hsq : (x ^ q) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hq, pow_orderOf_eq_one]
  have hne1 : x ^ q ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    have := Nat.le_of_dvd hq_pos hdvd
    omega
  have hneg1 : x ^ q = -1 := by
    have hfac : (x ^ q - 1) * (x ^ q + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso; exact hne1 (sub_eq_zero.mp h)
    · exact eq_neg_of_add_eq_zero_left h
  have hsum : x ^ q + x⁻¹ ^ q = -2 := by
    rw [inv_pow, hneg1, inv_neg, inv_one]
    ring
  rw [hsum]
  have : (-2 : ZMod p) = ((p - 2 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    norm_num
  rw [this, ZMod.val_natCast_of_lt (by omega)]

lemma order_five_bounds {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) (hg : orderOf x = 5) :
    p % 5 = 1 ∧ 11 ≤ p ∧
    ((p : ℝ) - 1) / 2 ≤ (fp p x : ℝ) ∧
    (fp p x : ℝ) ≤ (p : ℝ) - Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2 := by
  have hp : p.Prime := Fact.out
  have hdvd : 5 ∣ p - 1 := by
    rw [← hg]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  have hp_mod : p % 5 = 1 := by
    have := hp.two_le
    omega
  have hp11 : 11 ≤ p := by
    by_contra hlt
    have hp_ge2 := hp.two_le
    interval_cases p <;> first | exact absurd hp_mod (by decide) | exact absurd hp (by norm_num)
  have hx5 : x ^ 5 = 1 := by rw [← hg, pow_orderOf_eq_one]
  have hx_ne_pow : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), x ^ k ≠ 1 := by
    intro k hk h1
    have h5dvd := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h5dvd
    fin_cases hk <;> norm_num at h5dvd
  have hsum5 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 := by
    have hfac : (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 := by linear_combination hx5
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso; exact hx_ne_pow 1 (by simp) (by simpa using sub_eq_zero.mp h)
    · exact h
  let u : ZMod p := x + x⁻¹
  let v : ZMod p := x ^ 2 + x⁻¹ ^ 2
  have hinv1 : x⁻¹ = x ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination hx5)
  have hinv2 : x⁻¹ ^ 2 = x ^ 3 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hx5)
  have huv_add : u + v = -1 := by
    change (x + x⁻¹) + (x ^ 2 + x⁻¹ ^ 2) = -1
    rw [hinv2, hinv1]
    linear_combination hsum5
  have hquad_u : u ^ 2 + u - 1 = 0 := by
    change (x + x⁻¹) ^ 2 + (x + x⁻¹) - 1 = 0
    rw [hinv1]
    linear_combination (x ^ 3 + 2) * hx5 + hsum5
  have hquad_v : v ^ 2 + v - 1 = 0 := by
    change (x ^ 2 + x⁻¹ ^ 2) ^ 2 + (x ^ 2 + x⁻¹ ^ 2) - 1 = 0
    rw [hinv2]
    linear_combination (x + 2) * hx5 + hsum5
  let A : ℕ := u.val
  let B : ℕ := v.val
  have hA_lt : A < p := ZMod.val_lt u
  have hB_lt : B < p := ZMod.val_lt v
  have hA_ne0 : A ≠ 0 := by
    intro h0
    have hu0 : u = 0 := ZMod.val_injective p (by simpa [A] using h0)
    rw [hu0] at hquad_u
    norm_num at hquad_u
  have hB_ne0 : B ≠ 0 := by
    intro h0
    have hv0 : v = 0 := ZMod.val_injective p (by simpa [B] using h0)
    rw [hv0] at hquad_v
    norm_num at hquad_v
  have hAB_sum : A + B = p - 1 := by
    have hmod : ((A + B : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val u, ZMod.natCast_zmod_val v, huv_add,
        Nat.cast_sub hp.pos, ZMod.natCast_self]
      ring
    have hdvd_eq : (A + B) % p = p - 1 := by
      have hv := congr_arg ZMod.val hmod
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    by_cases hlt : A + B < p
    · rwa [Nat.mod_eq_of_lt hlt] at hdvd_eq
    · have hsub_lt : A + B - p < p := by omega
      have hmod2 : (A + B) % p = A + B - p := by
        have hsplit : A + B = (A + B - p) + p := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod2] at hdvd_eq
      omega
  have hquad_lb : ∀ (w : ZMod p), w ^ 2 + w - 1 = 0 → w.val ≠ 0 →
      Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2 ≤ (w.val : ℝ) := by
    intro w hw hwn0
    have hw1 : 1 ≤ w.val := Nat.one_le_iff_ne_zero.mpr hwn0
    have hw_sq_ge2 : 2 ≤ w.val ^ 2 + w.val := by nlinarith
    have hw_dvd : p ∣ w.val ^ 2 + w.val - 1 := by
      refine (ZMod.natCast_eq_zero_iff _ p).mp ?_
      rw [Nat.cast_sub (by omega : 1 ≤ w.val ^ 2 + w.val)]
      push_cast
      rw [ZMod.natCast_zmod_val w]
      exact hw
    have hw_pos : 0 < w.val ^ 2 + w.val - 1 := by omega
    have hw_ge : p ≤ w.val ^ 2 + w.val - 1 := Nat.le_of_dvd hw_pos hw_dvd
    have hw_real : (p : ℝ) + 5 / 4 ≤ ((w.val : ℝ) + 1 / 2) ^ 2 := by
      have h1 : (p : ℝ) + 1 ≤ (w.val : ℝ) ^ 2 + (w.val : ℝ) := by
        have : p + 1 ≤ w.val ^ 2 + w.val := by omega
        exact_mod_cast this
      nlinarith
    have hsqrt_le : Real.sqrt ((p : ℝ) + 5 / 4) ≤ (w.val : ℝ) + 1 / 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (w.val : ℝ) + 1 / 2)]
      exact Real.sqrt_le_sqrt hw_real
    linarith
  have hA_lb : Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2 ≤ (A : ℝ) := hquad_lb u hquad_u hA_ne0
  have hB_lb : Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2 ≤ (B : ℝ) := hquad_lb v hquad_v hB_ne0
  have hA_mem : A ∈ valueSet p x :=
    (mem_valueSet_iff_exists_nat hx).mpr ⟨1, by omega, by simp [A, u]⟩
  have hB_mem : B ∈ valueSet p x :=
    (mem_valueSet_iff_exists_nat hx).mpr ⟨2, by omega, by simp [B, v]⟩
  have hval_le : ∀ k ∈ valueSet p x, k ≤ max A B := by
    intro k hk
    rcases (mem_valueSet_iff_exists_nat hx).mp hk with ⟨n, hn, rfl⟩
    rw [hg] at hn
    interval_cases n
    · have h2 : (x ^ 0 + x⁻¹ ^ 0).val = 2 := by
        have hlt2 : 2 < p := by omega
        simpa [one_add_one_eq_two] using ZMod.val_natCast_of_lt hlt2
      rw [h2]
      have : p - 1 ≤ 2 * max A B := by omega
      omega
    · have : (x ^ 1 + x⁻¹ ^ 1).val = A := by simp [A, u]
      rw [this]; exact le_max_left A B
    · have : (x ^ 2 + x⁻¹ ^ 2).val = B := by simp [B, v]
      rw [this]; exact le_max_right A B
    · have heq : x ^ 3 + x⁻¹ ^ 3 = v := by
        change x ^ 3 + x⁻¹ ^ 3 = x ^ 2 + x⁻¹ ^ 2
        have h3 : x ^ 3 = x⁻¹ ^ 2 := hinv2.symm
        have hi3 : x⁻¹ ^ 3 = x ^ 2 := by
          rw [inv_pow]
          exact inv_eq_of_mul_eq_one_right (by linear_combination hx5)
        rw [h3, hi3, add_comm]
      rw [heq]; exact le_max_right A B
    · have heq : x ^ 4 + x⁻¹ ^ 4 = u := by
        change x ^ 4 + x⁻¹ ^ 4 = x + x⁻¹
        have h4 : x ^ 4 = x⁻¹ := hinv1.symm
        have hi4 : x⁻¹ ^ 4 = x := by
          rw [inv_pow]
          exact inv_eq_of_mul_eq_one_right (by linear_combination hx5)
        rw [h4, hi4, add_comm]
      rw [heq]; exact le_max_left A B
  have hfp_eq : fp p x = max A B := by
    apply le_antisymm
    · rw [fp, Finset.sup_le_iff]; exact hval_le
    · exact max_le (Finset.le_sup (f := id) hA_mem) (Finset.le_sup (f := id) hB_mem)
  have hAB_real : (A : ℝ) + (B : ℝ) = (p : ℝ) - 1 := by
    have : ((A + B : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hAB_sum
    rw [Nat.cast_add, Nat.cast_sub hp.pos] at this
    simpa using this
  have hlb : ((p : ℝ) - 1) / 2 ≤ (fp p x : ℝ) := by
    rw [hfp_eq, Nat.cast_max]
    have h1 : (A : ℝ) ≤ max (A : ℝ) (B : ℝ) := le_max_left _ _
    have h2 : (B : ℝ) ≤ max (A : ℝ) (B : ℝ) := le_max_right _ _
    linarith
  have hub : (fp p x : ℝ) ≤ (p : ℝ) - Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2 := by
    rw [hfp_eq, Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  exact ⟨hp_mod, hp11, hlb, hub⟩

lemma valueSet_17_2 : valueSet 17 (2 : ZMod 17) = {2, 11, 0, 6, 15} := by
  have hinv : (2 : ZMod 17)⁻¹ = 9 := by
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    convert inv_eq_of_mul_eq_one_right (show (2 : ZMod 17) * 9 = 1 by rfl)
  unfold valueSet
  rw [hinv]
  decide

lemma fp_3_eq_two (x : ZMod 3) (hx : x ≠ 0) : fp 3 x = 2 := by
  fin_cases x
  · contradiction
  · have hinv : (1 : ZMod 3)⁻¹ = 1 := inv_one
    change ((Finset.range 3).image (fun n => ((1 : ZMod 3) ^ n + (1 : ZMod 3)⁻¹ ^ n).val)).sup id = 2
    rw [hinv]; decide
  · have hinv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (show (2 : ZMod 3) * 2 = 1 by decide)
    change ((Finset.range 3).image (fun n => ((2 : ZMod 3) ^ n + (2 : ZMod 3)⁻¹ ^ n).val)).sup id = 2
    rw [hinv]; decide

lemma fp_11_3 : fp 11 (3 : ZMod 11) = 7 := by
  have hinv : (3 : ZMod 11)⁻¹ = 4 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    convert inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by rfl)
  unfold fp valueSet
  rw [hinv]
  decide

end OMA.P_mo_221702_c2

theorem OMA.solution : type_of% @OMA.S_mo_221702_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Parent example p = 17, x = 2
    refine ⟨OMA.P_mo_221702_c2.valueSet_17_2, ?_⟩
    rw [fp, OMA.P_mo_221702_c2.valueSet_17_2]
    decide
  · -- Z-exponent equivalence and Lucas recurrence
    intro p _ x hx
    refine ⟨OMA.P_mo_221702_c2.zpow_mem_valueSet hx, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
    · intro n
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      calc
        x ^ (n + 2) + x⁻¹ ^ (n + 2)
            = (x + x⁻¹) * (x ^ (n + 1) + x⁻¹ ^ (n + 1)) -
                (x * x⁻¹) * (x ^ n + x⁻¹ ^ n) := by ring
        _ = (x + x⁻¹) * (x ^ (n + 1) + x⁻¹ ^ (n + 1)) -
                (x ^ n + x⁻¹ ^ n) := by rw [hmul, one_mul]
  · -- Quadratic / order criterion
    intro p _ hp3 x a hx
    exact OMA.P_mo_221702_c2.mem_valueSet_iff_quad hp3 hx
  · -- Special case p = 3
    exact OMA.P_mo_221702_c2.fp_3_eq_two
  · -- Orders 1, divisible by 3, and even not divisible by 3 for p >= 5
    intro p _ hp5 x hx
    refine ⟨?_, OMA.P_mo_221702_c2.fp_eq_pred_iff_dvd_three hp5 hx,
      OMA.P_mo_221702_c2.fp_eq_sub_two_of_even_not_dvd_three hp5 hx⟩
    intro h1
    have hvs : valueSet p x = {2} := by
      ext k
      rw [OMA.P_mo_221702_c2.mem_valueSet_iff_exists_nat hx, h1, Finset.mem_singleton]
      constructor
      · rintro ⟨n, hn, rfl⟩
        have hn0 : n = 0 := by omega
        subst hn0
        simpa [one_add_one_eq_two] using ZMod.val_natCast_of_lt (by omega : 2 < p)
      · rintro rfl
        exact ⟨0, by omega, by simpa [one_add_one_eq_two] using ZMod.val_natCast_of_lt (by omega : 2 < p)⟩
    rw [fp, hvs]
    simp
  · -- Order 5 bounds
    intro p _ x hx hg
    exact OMA.P_mo_221702_c2.order_five_bounds hx hg
  · -- Sharpness witness at p = 11, x = 3
    refine ⟨(3 : ZMod 11), by decide, ?_, ?_⟩
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      apply orderOf_eq_prime
      · decide
      · decide
    · rw [OMA.P_mo_221702_c2.fp_11_3]
      have hsqrt : Real.sqrt ((11 : ℝ) + 5 / 4) = 7 / 2 := by
        rw [show (11 : ℝ) + 5 / 4 = (7 / 2) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hsqrt]
      norm_num
