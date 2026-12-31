import OMAStatements.S_mo_357453_c2

namespace OMA.P_mo_357453_c2

open OMA.S_mo_357453_c2

lemma propP_iff_centralizer_comm (G : Type) [Group G] :
    PropP G ↔ ∀ x : G, x ∉ Subgroup.center G →
      ∀ a ∈ Subgroup.centralizer {x}, ∀ b ∈ Subgroup.centralizer {x}, a * b = b * a := by
  constructor
  · intro hP x hx a ha b hb
    have hnx : ∃ z : G, z * x ≠ x * z := by
      by_contra hall
      push Not at hall
      exact hx (Subgroup.mem_center_iff.mpr hall)
    by_cases haZ : a ∈ Subgroup.center G
    · exact Subgroup.mem_center_iff.mp haZ b |>.symm
    · have hna : ∃ z : G, z * a ≠ a * z := by
        by_contra hall
        push Not at hall
        exact haZ (Subgroup.mem_center_iff.mpr hall)
      have hax : a * x = x * a := (Subgroup.mem_centralizer_iff.mp ha x rfl).symm
      have hbx : b * x = x * b := (Subgroup.mem_centralizer_iff.mp hb x rfl).symm
      exact ((hP x a hnx hna hax b).mpr hbx).symm
  · intro hcomm x y hnx hny hyx z
    have hxZ : x ∉ Subgroup.center G := by
      intro hmem
      rcases hnx with ⟨w, hw⟩
      exact hw (Subgroup.mem_center_iff.mp hmem w)
    have hyZ : y ∉ Subgroup.center G := by
      intro hmem
      rcases hny with ⟨w, hw⟩
      exact hw (Subgroup.mem_center_iff.mp hmem w)
    have hy_in : y ∈ Subgroup.centralizer {x} :=
      Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [hw]; exact hyx.symm
    have hx_in : x ∈ Subgroup.centralizer {y} :=
      Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [hw]; exact hyx
    constructor
    · intro hzy
      have hz_in : z ∈ Subgroup.centralizer {y} :=
        Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [hw]; exact hzy.symm
      exact hcomm y hyZ z hz_in x hx_in
    · intro hzx
      have hz_in : z ∈ Subgroup.centralizer {x} :=
        Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [hw]; exact hzx.symm
      exact hcomm x hxZ z hz_in y hy_in

lemma propP_of_injective {G H : Type} [Group G] [Group H]
    (hH : PropP H) (f : G →* H) (hf : Function.Injective f) : PropP G := by
  rw [propP_iff_centralizer_comm] at hH ⊢
  intro x hx a ha b hb
  by_cases hfxZ : f x ∈ Subgroup.center H
  · -- f x commutes with everything in H, so x commutes with everything in G
    exfalso; apply hx
    rw [Subgroup.mem_center_iff]
    intro g
    apply hf
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp hfxZ (f g)
  · apply hf
    rw [map_mul, map_mul]
    have hax : f a ∈ Subgroup.centralizer {f x} :=
      Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [hw, ← map_mul, ← map_mul]
        exact congrArg f (Subgroup.mem_centralizer_iff.mp ha x rfl)
    have hbx : f b ∈ Subgroup.centralizer {f x} :=
      Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [hw, ← map_mul, ← map_mul]
        exact congrArg f (Subgroup.mem_centralizer_iff.mp hb x rfl)
    exact hH (f x) hfxZ (f a) hax (f b) hbx

lemma propP_subgroup (G : Type) [Group G] (hG : PropP G) (H : Subgroup G) : PropP H :=
  propP_of_injective hG H.subtype Subtype.val_injective

/-- If `G` fails property `(P)`, then `[G : Z(G)] = f1 * f2 * f3` with `2 ≤ f1`, `2 ≤ f3`,
`4 ≤ f2`, and `f2` not prime. -/
lemma index_factorization_of_not_propP {G : Type} [Group G] [Fintype G] (hnot : ¬ PropP G) :
    ∃ f1 f2 f3 : ℕ, 2 ≤ f1 ∧ 4 ≤ f2 ∧ ¬ f2.Prime ∧ 2 ≤ f3 ∧
      Nat.card (G ⧸ Subgroup.center G) = f1 * f2 * f3 := by
  rw [propP_iff_centralizer_comm] at hnot
  push Not at hnot
  rcases hnot with ⟨x, hxZ, a, ha, b, hb, hne⟩
  let H : Subgroup G := Subgroup.centralizer {x}
  let Z : Subgroup G := Subgroup.center G
  let ZH : Subgroup H := Subgroup.center H
  let ZH_G : Subgroup G := ZH.map H.subtype
  have hZ_le_H : Z ≤ H := fun g hg =>
    Subgroup.mem_centralizer_iff.mpr fun w _ => Subgroup.mem_center_iff.mp hg w
  have hZ_le_ZHG : Z ≤ ZH_G := fun g hg =>
    ⟨⟨g, hZ_le_H hg⟩, Subgroup.mem_center_iff.mpr fun h =>
      Subtype.ext (Subgroup.mem_center_iff.mp hg h.val), rfl⟩
  have hZHG_le_H : ZH_G ≤ H := by
    rintro g ⟨h, _, rfl⟩; exact h.property
  have hZ_lt_ZHG : Z < ZH_G := lt_of_le_of_ne hZ_le_ZHG fun heq => by
    have hxH : x ∈ H := Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [hw]
    have hxZH : (⟨x, hxH⟩ : H) ∈ ZH :=
      Subgroup.mem_center_iff.mpr fun h =>
        Subtype.ext (Subgroup.mem_centralizer_iff.mp h.property x rfl).symm
    change x ∉ Z at hxZ
    rw [heq] at hxZ
    exact hxZ ⟨⟨x, hxH⟩, hxZH, rfl⟩
  have hH_lt_G : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    apply hxZ; rw [Subgroup.mem_center_iff]; intro g
    have hg : g ∈ H := htop ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
  let f1 := H.index
  let f2 := ZH.index
  let f3 := Z.relIndex ZH_G
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hf1_ge2 : 2 ≤ f1 := by
    have hpos : 0 < f1 := Nat.pos_of_ne_zero fun hz => by
      have : Nat.card H * f1 = Nat.card G := H.card_mul_index
      rw [hz, mul_zero] at this; omega
    by_contra hlt
    have h1 : f1 = 1 := by omega
    exact (ne_of_lt hH_lt_G) (Subgroup.index_eq_one.mp h1)
  have hZH_card : Nat.card ZH = Nat.card ZH_G :=
    Nat.card_congr (Equiv.ofBijective (fun z : ZH => (⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩ : ZH_G))
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ZH_G => t.val) h)),
       fun ⟨_, h, hh, hg⟩ => ⟨⟨h, hh⟩, Subtype.ext hg⟩⟩)
  have hcard_prod : Nat.card Z * f3 * f2 * f1 = Nat.card G := by
    have h1 : Nat.card Z * f3 = Nat.card ZH_G := by
      have := Subgroup.card_mul_index (Z.subgroupOf ZH_G)
      have hrel : (Z.subgroupOf ZH_G).index = f3 := rfl
      have hcz : Nat.card (Z.subgroupOf ZH_G) = Nat.card Z :=
        Nat.card_congr (Equiv.ofBijective (fun z => (⟨z.val.val, z.property⟩ : Z))
          ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : Z => t.val) h)),
           fun ⟨g, hg⟩ => ⟨⟨⟨g, hZ_le_ZHG hg⟩, hg⟩, rfl⟩⟩)
      rw [hcz, hrel] at this; exact this
    have h2 : Nat.card ZH * f2 = Nat.card H := Subgroup.card_mul_index ZH
    have h3 : Nat.card H * f1 = Nat.card G := Subgroup.card_mul_index H
    calc Nat.card Z * f3 * f2 * f1
        = Nat.card ZH_G * f2 * f1 := by rw [h1]
      _ = Nat.card ZH * f2 * f1 := by rw [hZH_card]
      _ = Nat.card H * f1 := by rw [h2]
      _ = Nat.card G := h3
  have hZ_mul : Nat.card Z * Nat.card (G ⧸ Z) = Nat.card G := by
    have := Subgroup.card_mul_index Z
    rwa [Subgroup.index_eq_card] at this
  have hfac : Nat.card (G ⧸ Z) = f1 * f2 * f3 := by
    have hzpos : 0 < Nat.card Z := Nat.card_pos
    have : Nat.card Z * (f1 * f2 * f3) = Nat.card Z * Nat.card (G ⧸ Z) := by
      linarith [hcard_prod, hZ_mul]
    exact (Nat.eq_of_mul_eq_mul_left hzpos this).symm
  have hf3_ge2 : 2 ≤ f3 := by
    have hpos : 0 < f3 := Nat.pos_of_ne_zero fun hz => by
      have := congrArg (· = 0) hcard_prod; simp [hz] at this
    by_contra hlt
    have h1 : f3 = 1 := by omega
    have htop : Z.subgroupOf ZH_G = ⊤ := Subgroup.index_eq_one.mp h1
    apply ne_of_lt hZ_lt_ZHG
    refine le_antisymm hZ_le_ZHG fun g hg => ?_
    have : (⟨g, hg⟩ : ZH_G) ∈ Z.subgroupOf ZH_G := htop ▸ Subgroup.mem_top _
    exact this
  have hf2_not_prime : ¬ f2.Prime := by
    intro hp
    have hcard_q : Nat.card (H ⧸ ZH) = f2 := (Subgroup.index_eq_card ZH).symm
    have : Fact f2.Prime := ⟨hp⟩
    have : IsCyclic (H ⧸ ZH) := isCyclic_of_prime_card hcard_q
    have hcommH : IsMulCommutative H :=
      MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' ZH)
        (QuotientGroup.ker_mk' ZH).le
    exact hne (congrArg Subtype.val (hcommH.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
  have hf2_ge4 : 4 ≤ f2 := by
    have hpos : 0 < f2 := Nat.pos_of_ne_zero fun hz => by
      have := congrArg (· = 0) hcard_prod; simp [hz] at this
    have hf2_ne1 : f2 ≠ 1 := fun h1 => by
      have htop : ZH = ⊤ := Subgroup.index_eq_one.mp h1
      have haZ : (⟨a, ha⟩ : H) ∈ ZH := htop ▸ Subgroup.mem_top _
      exact hne (congrArg Subtype.val (Subgroup.mem_center_iff.mp haZ ⟨b, hb⟩)).symm
    have hf2_ne2 : f2 ≠ 2 := fun h2 => hf2_not_prime (h2 ▸ by norm_num)
    have hf2_ne3 : f2 ≠ 3 := fun h3 => hf2_not_prime (h3 ▸ by norm_num)
    omega
  exact ⟨f1, f2, f3, hf1_ge2, hf2_ge4, hf2_not_prime, hf3_ge2, hfac⟩

lemma propP_of_card_quot_center_pq (G : Type) [Group G] [Fintype G] (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card (G ⧸ Subgroup.center G) = p * q) : PropP G := by
  by_contra hnot
  rcases index_factorization_of_not_propP hnot with ⟨f1, f2, f3, hf1, hf2, _, hf3, hfac⟩
  have hmul : f1 * f2 * f3 = p * q := hfac.symm.trans hcard
  have hge : 16 ≤ f1 * f2 * f3 := by
    calc 16 = 2 * 4 * 2 := by norm_num
      _ ≤ f1 * f2 * f3 := by gcongr
  have hdvd : f1 ∣ p * q := ⟨f2 * f3, by linarith⟩
  rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, hab⟩
  have ha_cases := hp.eq_one_or_self_of_dvd a ha
  have hb_cases := hq.eq_one_or_self_of_dvd b hb
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
  · omega
  · have : f2 * f3 = p := by nlinarith
    have := hp.eq_one_or_self_of_dvd f3 ⟨f2, by linarith⟩
    rcases this with h | h <;> nlinarith
  · have : f2 * f3 = q := by nlinarith
    have := hq.eq_one_or_self_of_dvd f3 ⟨f2, by linarith⟩
    rcases this with h | h <;> nlinarith
  · have hpos_ab : 0 < a * b := Nat.mul_pos hp.pos hq.pos
    have hf23 : 8 ≤ f2 * f3 := Nat.mul_le_mul hf2 hf3
    have hlt_ab : a * b < a * b * (f2 * f3) :=
      lt_mul_of_one_lt_right hpos_ab (by omega)
    rw [show a * b * (f2 * f3) = f1 * f2 * f3 by rw [← hab]; ring] at hlt_ab
    omega

lemma propP_of_card_quot_center_lt24 (G : Type) [Group G] [Fintype G]
    (hlt : Nat.card (G ⧸ Subgroup.center G) < 24)
    (hne16 : Nat.card (G ⧸ Subgroup.center G) ≠ 16) : PropP G := by
  by_contra hnot
  rcases index_factorization_of_not_propP hnot with ⟨f1, f2, f3, hf1, hf2, hnp, hf3, hfac⟩
  rw [hfac] at hlt hne16
  have hf2_lt6 : f2 < 6 := by
    by_contra h; push Not at h
    have : 24 ≤ f1 * f2 * f3 := by
      calc 24 = 2 * 6 * 2 := by norm_num
        _ ≤ f1 * f2 * f3 := by gcongr
    omega
  have hf2_eq4 : f2 = 4 := by
    have : f2 = 4 ∨ f2 = 5 := by omega
    rcases this with h | h
    · exact h
    · exact absurd (h ▸ by norm_num : f2.Prime) hnp
  subst hf2_eq4
  have h13 : f1 * f3 < 6 := by nlinarith
  have h13_eq4 : f1 * f3 = 4 := by
    have hge : 4 ≤ f1 * f3 := Nat.mul_le_mul hf1 hf3
    have hf1_lt3 : f1 < 3 := by
      by_contra h; push Not at h
      have : 6 ≤ f1 * f3 := by
        calc 6 = 3 * 2 := by norm_num
          _ ≤ f1 * f3 := by gcongr
      omega
    have hf3_lt3 : f3 < 3 := by
      by_contra h; push Not at h
      have : 6 ≤ f1 * f3 := by
        calc 6 = 2 * 3 := by norm_num
          _ ≤ f1 * f3 := by gcongr
      omega
    have : f1 = 2 := by omega
    have : f3 = 2 := by omega
    subst f1; subst f3; norm_num
  exact hne16 (by linarith)

lemma propP_of_card_lt24 (G : Type) [Group G] [Fintype G] (hlt : Fintype.card G < 24) : PropP G := by
  have hZ_mul : Nat.card (Subgroup.center G) * Nat.card (G ⧸ Subgroup.center G) = Nat.card G := by
    have := Subgroup.card_mul_index (Subgroup.center G)
    rwa [Subgroup.index_eq_card] at this
  have hq_le : Nat.card (G ⧸ Subgroup.center G) ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos ⟨Nat.card (Subgroup.center G), by linarith⟩
  have hcardG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  apply propP_of_card_quot_center_lt24 G (by omega)
  intro h16
  rw [h16] at hZ_mul
  have hzpos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
  have hz1 : Nat.card (Subgroup.center G) = 1 := by omega
  have hg16 : Nat.card G = 16 := by omega
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hpg : IsPGroup 2 G := IsPGroup.of_card (n := 4) (by rw [hg16]; norm_num)
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  omega

lemma propP_of_card_prime_cube (G : Type) [Group G] [Fintype G] (p : ℕ)
    (hp : p.Prime) (hcard : Fintype.card G = p ^ 3) : PropP G := by
  have : Fact p.Prime := ⟨hp⟩
  have hcardN : Nat.card G = p ^ 3 := by rw [Nat.card_eq_fintype_card, hcard]
  have hpg : IsPGroup p G := IsPGroup.of_card (n := 3) hcardN
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hge : 2 ≤ p ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega)
  have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hZ_mul : Nat.card (Subgroup.center G) * Nat.card (G ⧸ Subgroup.center G) = p ^ 3 := by
    have := Subgroup.card_mul_index (Subgroup.center G)
    rwa [Subgroup.index_eq_card, hcardN] at this
  have hzdvd : Nat.card (Subgroup.center G) ∣ p ^ 3 := ⟨_, hZ_mul.symm⟩
  rcases (Nat.dvd_prime_pow hp).mp hzdvd with ⟨k, hk, hzk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    have : k = 0 := by omega
    subst this; rw [pow_zero] at hzk; omega
  have hq : Nat.card (G ⧸ Subgroup.center G) = p ^ (3 - k) := by
    have hpow : p ^ k * Nat.card (G ⧸ Subgroup.center G) = p ^ k * p ^ (3 - k) := by
      rw [← hzk, hZ_mul, hzk, ← pow_add, Nat.add_sub_cancel' hk]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hpow
  interval_cases k
  · exact propP_of_card_quot_center_pq G p p hp hp (by simpa [pow_two] using hq)
  · rw [propP_iff_centralizer_comm]
    intro x hxZ
    have hcard_p : Nat.card (G ⧸ Subgroup.center G) = p := by simpa using hq
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hcard_p
    have hcomm : IsMulCommutative G :=
      MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.ker_mk' _).le
    intro a _ b _
    exact hcomm.is_comm.comm a b
  · rw [propP_iff_centralizer_comm]
    intro x hxZ
    exfalso
    have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by simpa using hq
    have htop : Subgroup.center G = ⊤ := Subgroup.index_eq_one.mp (by rwa [Subgroup.index_eq_card])
    exact hxZ (htop ▸ Subgroup.mem_top x)

lemma propP_dihedral (n : ℕ) (hn : 3 ≤ n) : PropP (DihedralGroup n) := by
  have : NeZero n := ⟨by omega⟩
  rw [propP_iff_centralizer_comm]
  intro x hxZ a ha b hb
  have hax : a * x = x * a := (Subgroup.mem_centralizer_iff.mp ha x rfl).symm
  have hbx : b * x = x * b := (Subgroup.mem_centralizer_iff.mp hb x rfl).symm
  cases x with
  | r i =>
    have h2i : i + i ≠ 0 := by
      intro hz; apply hxZ; rw [Subgroup.mem_center_iff]; intro g
      cases g with
      | r j => simp [DihedralGroup.r_mul_r, add_comm]
      | sr j =>
        simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
        congr 1
        exact eq_of_sub_eq_zero (by linear_combination hz)
    cases a with
    | r j =>
      cases b with
      | r k => simp [DihedralGroup.r_mul_r, add_comm]
      | sr k =>
        simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hbx
        exact absurd (by linear_combination hbx : i + i = 0) h2i
    | sr j =>
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hax
      exact absurd (by linear_combination hax : i + i = 0) h2i
  | sr i =>
    cases a with
    | r j =>
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hax
      have h2j : j + j = 0 := by linear_combination -hax
      cases b with
      | r k => simp [DihedralGroup.r_mul_r, add_comm]
      | sr k =>
        simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1; linear_combination -h2j
    | sr j =>
      simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq] at hax
      cases b with
      | r k =>
        simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hbx
        have h2k : k + k = 0 := by linear_combination -hbx
        simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
        congr 1; linear_combination h2k
      | sr k =>
        simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq] at hbx ⊢
        linear_combination hax - hbx

lemma propP_quaternion (n : ℕ) (hn : 2 ≤ n) : PropP (QuaternionGroup n) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [propP_iff_centralizer_comm]
  intro x hxZ a ha b hb
  have hax : a * x = x * a := (Subgroup.mem_centralizer_iff.mp ha x rfl).symm
  have hbx : b * x = x * b := (Subgroup.mem_centralizer_iff.mp hb x rfl).symm
  cases x with
  | a i =>
    have h2i : i + i ≠ 0 := by
      intro hz; apply hxZ; rw [Subgroup.mem_center_iff]; intro g
      cases g with
      | a j => simp [QuaternionGroup.a_mul_a, add_comm]
      | xa j =>
        simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
        congr 1; linear_combination hz
    cases a with
    | a j =>
      cases b with
      | a k => simp [QuaternionGroup.a_mul_a, add_comm]
      | xa k =>
        simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq] at hbx
        exact absurd (by linear_combination hbx : i + i = 0) h2i
    | xa j =>
      simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq] at hax
      exact absurd (by linear_combination hax : i + i = 0) h2i
  | xa i =>
    cases a with
    | a j =>
      simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq] at hax
      have h2j : j + j = 0 := by linear_combination -hax
      cases b with
      | a k => simp [QuaternionGroup.a_mul_a, add_comm]
      | xa k =>
        simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
        congr 1; linear_combination -h2j
    | xa j =>
      simp only [QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq] at hax
      cases b with
      | a k =>
        simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq] at hbx
        have h2k : k + k = 0 := by linear_combination -hbx
        simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
        congr 1; linear_combination h2k
      | xa k =>
        simp only [QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq] at hbx ⊢
        linear_combination hax - hbx

lemma gl2_comm_poly {K : Type} [Field K] (A M : Matrix (Fin 2) (Fin 2) K)
    (hnon : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0) (hcomm : M * A = A * M) :
    ∃ α β : K, M = α • (1 : Matrix (Fin 2) (Fin 2) K) + β • A := by
  have h00 : M 0 0 * A 0 0 + M 0 1 * A 1 0 = A 0 0 * M 0 0 + A 0 1 * M 1 0 := by
    have := congrArg (fun X => X 0 0) hcomm; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : M 0 0 * A 0 1 + M 0 1 * A 1 1 = A 0 0 * M 0 1 + A 0 1 * M 1 1 := by
    have := congrArg (fun X => X 0 1) hcomm; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : M 1 0 * A 0 0 + M 1 1 * A 1 0 = A 1 0 * M 0 0 + A 1 1 * M 1 0 := by
    have := congrArg (fun X => X 1 0) hcomm; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  rcases hnon with hb | hc
  · refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · exact (div_mul_cancel₀ (M 0 1) hb).symm
    · field_simp [hb]; linear_combination -h00
    · field_simp [hb]; linear_combination -h01
  · refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp [hc]; linear_combination h00
    · exact (div_mul_cancel₀ (M 1 0) hc).symm
    · field_simp [hc]; linear_combination h10

lemma propP_gl2 (K : Type) [Field K] : PropP (Matrix.GeneralLinearGroup (Fin 2) K) := by
  rw [propP_iff_centralizer_comm]
  intro A hAZ B hB C hC
  have hBA : (B : Matrix (Fin 2) (Fin 2) K) * A = A * B :=
    congrArg Units.val (Subgroup.mem_centralizer_iff.mp hB A rfl).symm
  have hCA : (C : Matrix (Fin 2) (Fin 2) K) * A = A * C :=
    congrArg Units.val (Subgroup.mem_centralizer_iff.mp hC A rfl).symm
  apply Units.ext
  by_cases hnon : (A : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 ∨ (A : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0
  · rcases gl2_comm_poly A.val B.val hnon hBA with ⟨α1, β1, hBeq⟩
    rcases gl2_comm_poly A.val C.val hnon hCA with ⟨α2, β2, hCeq⟩
    show (B : Matrix (Fin 2) (Fin 2) K) * C = C * B
    rw [hBeq, hCeq]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one, one_mul]
    rw [show α1 * α2 = α2 * α1 by ring, show α1 * β2 = β2 * α1 by ring,
        show β1 * α2 = α2 * β1 by ring, show β1 * β2 = β2 * β1 by ring]
    abel
  · push Not at hnon
    have hne : (A : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ (A : Matrix (Fin 2) (Fin 2) K) 1 1 := by
      intro heq; apply hAZ; rw [Subgroup.mem_center_iff]; intro G; apply Units.ext
      have hA_sc : (A : Matrix (Fin 2) (Fin 2) K) = A.val 0 0 • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hnon.1, hnon.2, heq]
      show (G : Matrix (Fin 2) (Fin 2) K) * A = A * G
      rw [hA_sc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hB01 : (B : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
      have := congrArg (fun X => X 0 1) hBA
      simp [Matrix.mul_apply, Fin.sum_univ_two, hnon.1] at this
      exact (mul_eq_zero.mp (by linear_combination this : (B : Matrix (Fin 2) (Fin 2) K) 0 1 *
        ((A : Matrix (Fin 2) (Fin 2) K) 1 1 - (A : Matrix (Fin 2) (Fin 2) K) 0 0) = 0)).resolve_right
        (sub_ne_zero.mpr hne.symm)
    have hB10 : (B : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
      have := congrArg (fun X => X 1 0) hBA
      simp [Matrix.mul_apply, Fin.sum_univ_two, hnon.2] at this
      exact (mul_eq_zero.mp (by linear_combination this : (B : Matrix (Fin 2) (Fin 2) K) 1 0 *
        ((A : Matrix (Fin 2) (Fin 2) K) 0 0 - (A : Matrix (Fin 2) (Fin 2) K) 1 1) = 0)).resolve_right
        (sub_ne_zero.mpr hne)
    have hC01 : (C : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
      have := congrArg (fun X => X 0 1) hCA
      simp [Matrix.mul_apply, Fin.sum_univ_two, hnon.1] at this
      exact (mul_eq_zero.mp (by linear_combination this : (C : Matrix (Fin 2) (Fin 2) K) 0 1 *
        ((A : Matrix (Fin 2) (Fin 2) K) 1 1 - (A : Matrix (Fin 2) (Fin 2) K) 0 0) = 0)).resolve_right
        (sub_ne_zero.mpr hne.symm)
    have hC10 : (C : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
      have := congrArg (fun X => X 1 0) hCA
      simp [Matrix.mul_apply, Fin.sum_univ_two, hnon.2] at this
      exact (mul_eq_zero.mp (by linear_combination this : (C : Matrix (Fin 2) (Fin 2) K) 1 0 *
        ((A : Matrix (Fin 2) (Fin 2) K) 0 0 - (A : Matrix (Fin 2) (Fin 2) K) 1 1) = 0)).resolve_right
        (sub_ne_zero.mpr hne)
    show (B : Matrix (Fin 2) (Fin 2) K) * C = C * B
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hB01, hB10, hC01, hC10, mul_comm]

lemma propP_sl2 (K : Type) [Field K] : PropP (Matrix.SpecialLinearGroup (Fin 2) K) :=
  propP_of_injective (propP_gl2 K) Matrix.SpecialLinearGroup.toGL fun _ _ h =>
    Subtype.ext (congrArg Units.val h)

lemma not_propP_s4 : ¬ PropP (Equiv.Perm (Fin 4)) := by
  intro hP
  let x : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let y : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  let z : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hnx : ∃ w, w * x ≠ x * w := ⟨Equiv.swap 0 1, by decide⟩
  have hny : ∃ w, w * y ≠ y * w := ⟨Equiv.swap 0 1, by decide⟩
  have hyx : y * x = x * y := by decide
  have hzx : z * x = x * z := by decide
  have hzy : z * y ≠ y * z := by decide
  exact hzy ((hP x y hnx hny hyx z).mpr hzx)

lemma not_propP_sn (n : ℕ) (hn : 5 ≤ n) : ¬ PropP (Equiv.Perm (Fin n)) := by
  intro hP
  let e : Fin 5 ↪ Fin n := Fin.castLEEmb hn
  let x : Equiv.Perm (Fin n) := Equiv.swap (e 0) (e 1)
  let y : Equiv.Perm (Fin n) := Equiv.swap (e 2) (e 3)
  let z : Equiv.Perm (Fin n) := Equiv.swap (e 1) (e 4)
  have hne : ∀ i j : Fin 5, i ≠ j → e i ≠ e j := fun i j h heq => h (e.injective heq)
  have hnx : ∃ w : Equiv.Perm (Fin n), w * x ≠ x * w :=
    ⟨z, fun h => by
      have := congrArg (fun p : Equiv.Perm (Fin n) => p (e 0)) h
      simp [x, z, Equiv.swap_apply_of_ne_of_ne (hne 0 1 (by decide)) (hne 0 4 (by decide))] at this⟩
  have hny : ∃ w : Equiv.Perm (Fin n), w * y ≠ y * w :=
    ⟨Equiv.swap (e 3) (e 4), fun h => by
      have := congrArg (fun p : Equiv.Perm (Fin n) => p (e 2)) h
      simp [y, Equiv.swap_apply_of_ne_of_ne (hne 2 3 (by decide)) (hne 2 4 (by decide))] at this⟩
  have hyx : y * x = x * y := by
    ext a
    simp only [Equiv.Perm.mul_apply, x, y]
    by_cases h0 : a = e 0
    · subst h0; simp [Equiv.swap_apply_of_ne_of_ne (hne 0 2 (by decide)) (hne 0 3 (by decide)),
        Equiv.swap_apply_of_ne_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide))]
    · by_cases h1 : a = e 1
      · subst h1; simp [Equiv.swap_apply_of_ne_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide)),
          Equiv.swap_apply_of_ne_of_ne (hne 0 2 (by decide)) (hne 0 3 (by decide))]
      · simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
        by_cases h2 : a = e 2
        · subst h2; simp [Equiv.swap_apply_of_ne_of_ne (hne 3 0 (by decide)) (hne 3 1 (by decide))]
        · by_cases h3 : a = e 3
          · subst h3; simp [Equiv.swap_apply_of_ne_of_ne (hne 2 0 (by decide)) (hne 2 1 (by decide))]
          · simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hzy : z * y = y * z := by
    ext a
    simp only [Equiv.Perm.mul_apply, y, z]
    by_cases h1 : a = e 1
    · subst h1; simp [Equiv.swap_apply_of_ne_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide)),
        Equiv.swap_apply_of_ne_of_ne (hne 4 2 (by decide)) (hne 4 3 (by decide))]
    · by_cases h4 : a = e 4
      · subst h4; simp [Equiv.swap_apply_of_ne_of_ne (hne 4 2 (by decide)) (hne 4 3 (by decide)),
          Equiv.swap_apply_of_ne_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide))]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h4]
        by_cases h2 : a = e 2
        · subst h2; simp [Equiv.swap_apply_of_ne_of_ne (hne 3 1 (by decide)) (hne 3 4 (by decide))]
        · by_cases h3 : a = e 3
          · subst h3; simp [Equiv.swap_apply_of_ne_of_ne (hne 2 1 (by decide)) (hne 2 4 (by decide))]
          · simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h4]
  have hzx : z * x ≠ x * z := fun h => by
    have := congrArg (fun p : Equiv.Perm (Fin n) => p (e 0)) h
    simp [x, z, Equiv.swap_apply_of_ne_of_ne (hne 0 1 (by decide)) (hne 0 4 (by decide))] at this
  exact hzx ((hP x y hnx hny hyx z).mp hzy)

lemma propP_a4 : PropP (alternatingGroup (Fin 4)) := by
  apply propP_of_card_lt24
  have h : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
    have := card_alternatingGroup (α := Fin 4)
    simpa [show Nat.factorial 4 / 2 = 12 by decide] using this
  omega

private lemma perm5_of_tuple (a b c d e : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ s : Equiv.Perm (Fin 5), s 0 = a ∧ s 1 = b ∧ s 2 = c ∧ s 3 = d ∧ s 4 = e := by
  let f : Fin 5 → Fin 5
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first | exact absurd h hab | exact absurd h hac | exact absurd h had | exact absurd h hae
            | exact absurd h.symm hab | exact absurd h hbc | exact absurd h hbd | exact absurd h hbe
            | exact absurd h.symm hac | exact absurd h.symm hbc | exact absurd h hcd | exact absurd h hce
            | exact absurd h.symm had | exact absurd h.symm hbd | exact absurd h.symm hcd | exact absurd h hde
            | exact absurd h.symm hae | exact absurd h.symm hbe | exact absurd h.symm hce | exact absurd h.symm hde
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl, rfl⟩

private lemma pick_unused_two (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e : Fin 5, d ≠ e ∧
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by
  have hcard : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have hcc : ({a, b, c}ᶜ : Finset (Fin 5)).card = 2 := by
    rw [Finset.card_compl, hcard]; decide
  rcases Finset.card_eq_two.mp hcc with ⟨d, e, hde, heq⟩
  have hd : d ∉ ({a, b, c} : Finset (Fin 5)) := by
    have : d ∈ ({a, b, c}ᶜ : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self d {e}
    simpa using this
  have he : e ∉ ({a, b, c} : Finset (Fin 5)) := by
    have : e ∈ ({a, b, c}ᶜ : Finset (Fin 5)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    simpa using this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
  exact ⟨d, e, hde, hd.1, hd.2.1, hd.2.2, he.1, he.2.1, he.2.2⟩

private lemma pick_unused_one (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  have hcard : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hcc : ({a, b, c, d}ᶜ : Finset (Fin 5)).card = 1 := by
    rw [Finset.card_compl, hcard]; decide
  rcases Finset.card_eq_one.mp hcc with ⟨e, heq⟩
  have he : e ∉ ({a, b, c, d} : Finset (Fin 5)) := by
    have : e ∈ ({a, b, c, d}ᶜ : Finset (Fin 5)) := heq ▸ Finset.mem_singleton_self e
    simpa using this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  exact ⟨e, he.1, he.2.1, he.2.2.1, he.2.2.2⟩

private lemma fin5_cases_five (a b c d e x : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  rcases perm5_of_tuple a b c d e hab hac had hae hbc hbd hbe hcd hce hde with
    ⟨s, hs0, hs1, hs2, hs3, hs4⟩
  have := s.symm.apply_symm_apply x
  have hfx := s.apply_symm_apply x
  generalize s.symm x = i at hfx
  fin_cases i
  · left; exact hfx.symm.trans hs0
  · right; left; exact hfx.symm.trans hs1
  · right; right; left; exact hfx.symm.trans hs2
  · right; right; right; left; exact hfx.symm.trans hs3
  · right; right; right; right; exact hfx.symm.trans hs4

private lemma perm5_comm_rep (c : Equiv.Perm (Fin 5))
    (h : c = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
         c = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
         c = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4)
    (q r : Equiv.Perm (Fin 5))
    (hq : Equiv.Perm.sign q = 1) (hr : Equiv.Perm.sign r = 1)
    (hqc : q * c = c * q) (hrc : r * c = c * r) : q * r = r * q := by
  have hmem_c3 : ∀ y : Equiv.Perm (Fin 5),
      Equiv.Perm.sign y = 1 →
      y * (Equiv.swap 0 1 * Equiv.swap 1 2) = (Equiv.swap 0 1 * Equiv.swap 1 2) * y →
      y = 1 ∨ y = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      y = (Equiv.swap 0 1 * Equiv.swap 1 2) ^ 2 := by
    intro y hy hcomm
    set c3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hyk : ∀ k : Fin 5, c3 (y k) = y (c3 k) := fun k => by
      simpa [Equiv.Perm.mul_apply] using (congrArg (fun p : Equiv.Perm (Fin 5) => p k) hcomm).symm
    have hfix : ∀ k : Fin 5, c3 k = k → y k = 3 ∨ y k = 4 := fun k hk => by
      have := hyk k; rw [hk] at this
      have : ∀ z : Fin 5, c3 z = z → z = 3 ∨ z = 4 := by decide
      exact this (y k) ‹_›
    have hy3 : y 3 = 3 ∨ y 3 = 4 := hfix 3 (by decide)
    have hy4 : y 4 = 3 ∨ y 4 = 4 := hfix 4 (by decide)
    have hmov : ∀ k : Fin 5, c3 k ≠ k → y k = 0 ∨ y k = 1 ∨ y k = 2 := fun k hk => by
      have : y k ≠ 3 ∧ y k ≠ 4 := ⟨fun h3 => hk (by
          have : y k = y 3 ∨ y k = y 4 := by
            rcases hy3 with h3' | h3' <;> rcases hy4 with h4' | h4'
            · exfalso; exact (by decide : (3 : Fin 5) ≠ 4) (y.injective (h3'.trans h4'.symm))
            · left; exact h3.trans h3'.symm
            · right; exact h3.trans h4'.symm
            · exfalso; exact (by decide : (3 : Fin 5) ≠ 4) (y.injective (h3'.trans h4'.symm))
          rcases this with he | he
          · exfalso; exact hk (by rw [y.injective he]; decide)
          · exfalso; exact hk (by rw [y.injective he]; decide)),
        fun h4 => hk (by
          have : y k = y 3 ∨ y k = y 4 := by
            rcases hy3 with h3' | h3' <;> rcases hy4 with h4' | h4'
            · exfalso; exact (by decide : (3 : Fin 5) ≠ 4) (y.injective (h3'.trans h4'.symm))
            · right; exact h4.trans h4'.symm
            · left; exact h4.trans h3'.symm
            · exfalso; exact (by decide : (3 : Fin 5) ≠ 4) (y.injective (h3'.trans h4'.symm))
          rcases this with he | he
          · exfalso; exact hk (by rw [y.injective he]; decide)
          · exfalso; exact hk (by rw [y.injective he]; decide))⟩
      have hv : ∀ z : Fin 5, z ≠ 3 ∧ z ≠ 4 → z = 0 ∨ z = 1 ∨ z = 2 := by decide
      exact hv (y k) this
    have hy0 : y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 := hmov 0 (by decide)
    have hstep1 : y 1 = c3 (y 0) := by
      have ht := hyk 0
      have h0 : c3 0 = 1 := by decide
      rw [h0] at ht
      exact ht.symm
    have hstep2 : y 2 = c3 (y 1) := by
      have ht := hyk 1
      have h1 : c3 1 = 2 := by decide
      rw [h1] at ht
      exact ht.symm
    have hfin_eq : ∀ (t : Equiv.Perm (Fin 5)),
        t 0 = y 0 → t 1 = y 1 → t 2 = y 2 → t 3 = y 3 → t 4 = y 4 → y = t := fun t h0 h1 h2 h3 h4 =>
      Equiv.ext fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · exact h4.symm
    rcases hy0 with h0 | h0 | h0 <;> rcases hy3 with h3 | h3 <;> rcases hy4 with h4 | h4
    all_goals try exact absurd (y.injective (h3.trans h4.symm)) (by decide)
    · left; exact hfin_eq 1 (by rw [h0]; decide) (by rw [hstep1, h0]; decide)
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; rfl) (by rw [h4]; rfl)
    · exfalso
      have heq := hfin_eq (Equiv.swap 3 4) (by rw [h0]; decide) (by rw [hstep1, h0]; decide)
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · right; left; exact hfin_eq c3 (by rw [h0]; decide) (by rw [hstep1, h0])
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
    · exfalso
      have heq := hfin_eq (c3 * Equiv.swap 3 4) (by rw [h0]; decide) (by rw [hstep1, h0]; decide)
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · right; right; exact hfin_eq (c3 ^ 2) (by rw [h0]; decide) (by rw [hstep1, h0]; decide)
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
    · exfalso
      have heq := hfin_eq (c3 ^ 2 * Equiv.swap 3 4) (by rw [h0]; decide) (by rw [hstep1, h0]; decide)
        (by rw [hstep2, hstep1, h0]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
  have hmem_c22 : ∀ y : Equiv.Perm (Fin 5),
      Equiv.Perm.sign y = 1 →
      y * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * y →
      y = 1 ∨ y = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      y = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ y = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    intro y hy hcomm
    set c22 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hyk : ∀ k : Fin 5, c22 (y k) = y (c22 k) := fun k => by
      simpa [Equiv.Perm.mul_apply] using (congrArg (fun p : Equiv.Perm (Fin 5) => p k) hcomm).symm
    have hy4 : y 4 = 4 := by
      have ht := hyk 4
      have h4 : c22 4 = 4 := by decide
      rw [h4] at ht
      have hfix4 : ∀ z : Fin 5, c22 z = z → z = 4 := by decide
      exact hfix4 (y 4) ht
    have hstep1 : y 1 = c22 (y 0) := by
      have ht := hyk 0
      have h0 : c22 0 = 1 := by decide
      rw [h0] at ht
      exact ht.symm
    have hstep3 : y 3 = c22 (y 2) := by
      have ht := hyk 2
      have h2 : c22 2 = 3 := by decide
      rw [h2] at ht
      exact ht.symm
    have hfin_eq : ∀ (t : Equiv.Perm (Fin 5)),
        t 0 = y 0 → t 1 = y 1 → t 2 = y 2 → t 3 = y 3 → t 4 = y 4 → y = t := fun t h0 h1 h2 h3 h4 =>
      Equiv.ext fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · exact h4.symm
    have hy0_ne4 : y 0 ≠ 4 := fun h0 => (by decide : (0 : Fin 5) ≠ 4) (y.injective (h0.trans hy4.symm))
    have hy2_ne4 : y 2 ≠ 4 := fun h2 => (by decide : (2 : Fin 5) ≠ 4) (y.injective (h2.trans hy4.symm))
    have hne02 : y 0 ≠ y 2 := fun h02 => (by decide : (0 : Fin 5) ≠ 2) (y.injective h02)
    have hne12 : c22 (y 0) ≠ y 2 := fun h12 => by
      rw [← hstep1] at h12; exact (by decide : (1 : Fin 5) ≠ 2) (y.injective h12)
    generalize h0 : y 0 = a at hy0_ne4 hstep1 hne02 hne12
    generalize h2 : y 2 = b at hy2_ne4 hstep3 hne02 hne12
    fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl hy0_ne4
    all_goals try exact absurd rfl hy2_ne4
    all_goals try exact absurd rfl hne02
    all_goals try exact absurd (by decide) hne12
    · left; exact hfin_eq 1 (by rw [h0]; decide) (by rw [hstep1]; decide)
        (by rw [h2]; decide) (by rw [hstep3]; decide) (by rw [hy4]; decide)
    · exfalso
      have heq := hfin_eq (Equiv.swap 2 3) (by rw [h0]; decide) (by rw [hstep1]; decide)
        (by rw [h2]; decide) (by rw [hstep3]; decide) (by rw [hy4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · exfalso
      have heq := hfin_eq (Equiv.swap 0 1) (by rw [h0]; decide) (by rw [hstep1]; decide)
        (by rw [h2]; decide) (by rw [hstep3]; decide) (by rw [hy4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · right; left; exact hfin_eq c22 (by rw [h0]; decide) (by rw [hstep1]; decide)
        (by rw [h2]; decide) (by rw [hstep3]; decide) (by rw [hy4]; decide)
    · right; right; left; exact hfin_eq (Equiv.swap 0 2 * Equiv.swap 1 3)
        (by rw [h0]; decide) (by rw [hstep1]; decide) (by rw [h2]; decide)
        (by rw [hstep3]; decide) (by rw [hy4]; decide)
    · exfalso
      have heq := hfin_eq (Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3)
        (by rw [h0]; decide) (by rw [hstep1]; decide) (by rw [h2]; decide)
        (by rw [hstep3]; decide) (by rw [hy4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · exfalso
      have heq := hfin_eq (Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2)
        (by rw [h0]; decide) (by rw [hstep1]; decide) (by rw [h2]; decide)
        (by rw [hstep3]; decide) (by rw [hy4]; decide)
      rw [heq] at hy; exact absurd hy (by decide)
    · right; right; right; exact hfin_eq (Equiv.swap 0 3 * Equiv.swap 1 2)
        (by rw [h0]; decide) (by rw [hstep1]; decide) (by rw [h2]; decide)
        (by rw [hstep3]; decide) (by rw [hy4]; decide)
  have hmem_c5 : ∀ y : Equiv.Perm (Fin 5),
      y * (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) =
        (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) * y →
      ∃ m : Fin 5, y = (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) ^ m.val := by
    intro y hcomm
    set c5 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
    have hyk : ∀ k : Fin 5, y (c5 k) = c5 (y k) := fun k => by
      simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm (Fin 5) => p k) hcomm
    have hstep : ∀ k : Fin 5, y (c5 k) = c5 (y k) := hyk
    refine ⟨y 0, ?_⟩
    have h0 : c5 0 = 1 := by decide
    have h1 : c5 1 = 2 := by decide
    have h2 : c5 2 = 3 := by decide
    have h3 : c5 3 = 4 := by decide
    have hy1 : y 1 = c5 (y 0) := by rw [← h0, hstep 0]
    have hy2 : y 2 = c5 (c5 (y 0)) := by rw [← h1, hstep 1, hy1]
    have hy3 : y 3 = c5 (c5 (c5 (y 0))) := by rw [← h2, hstep 2, hy2]
    have hy4 : y 4 = c5 (c5 (c5 (c5 (y 0)))) := by rw [← h3, hstep 3, hy3]
    have hfin_eq : ∀ (t : Equiv.Perm (Fin 5)),
        t 0 = y 0 → t 1 = y 1 → t 2 = y 2 → t 3 = y 3 → t 4 = y 4 → y = t := fun t h0 h1 h2 h3 h4 =>
      Equiv.ext fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · exact h4.symm
    generalize hm : y 0 = m at hy1 hy2 hy3 hy4 ⊢
    fin_cases m
    all_goals apply Equiv.ext; intro i; fin_cases i
    all_goals first
      | (change y 0 = _; rw [hm]; decide)
      | (change y 1 = _; rw [hy1]; decide)
      | (change y 2 = _; rw [hy2]; decide)
      | (change y 3 = _; rw [hy3]; decide)
      | (change y 4 = _; rw [hy4]; decide)
  rcases h with rfl | rfl | rfl
  · rcases hmem_c3 q hq hqc with rfl | rfl | rfl <;>
      rcases hmem_c3 r hr hrc with rfl | rfl | rfl <;> decide
  · rcases hmem_c22 q hq hqc with rfl | rfl | rfl | rfl <;>
      rcases hmem_c22 r hr hrc with rfl | rfl | rfl | rfl <;> decide
  · rcases hmem_c5 q hqc with ⟨m1, rfl⟩
    rcases hmem_c5 r hrc with ⟨m2, rfl⟩
    rw [← pow_add, ← pow_add, add_comm]

lemma propP_a5 : PropP (alternatingGroup (Fin 5)) := by
  rw [propP_iff_centralizer_comm]
  intro x hxZ a ha b hb
  have hax : a.val * x.val = x.val * a.val :=
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp ha x rfl).symm
  have hbx : b.val * x.val = x.val * b.val :=
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hb x rfl).symm
  have hx1 : x.val ≠ 1 := fun h => hxZ (by
    have : x = 1 := Subtype.ext h
    rw [this]; exact Subgroup.one_mem _)
  set p := x.val
  have hp_sign : Equiv.Perm.sign p = 1 := x.property
  have hconj : ∃ s : Equiv.Perm (Fin 5),
      s⁻¹ * p * s = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      s⁻¹ * p * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      s⁻¹ * p * s = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 := by
    have hmove : ∃ a0 : Fin 5, p a0 ≠ a0 := by
      by_contra hall; push Not at hall; apply hx1; exact Equiv.ext fun i => hall i
    by_cases h2 : ∃ a0 : Fin 5, p a0 ≠ a0 ∧ p (p a0) = a0
    · rcases h2 with ⟨a0, ha0, hpa0⟩
      set b0 := p a0
      have hne_ab : a0 ≠ b0 := ha0.symm
      have hother : ∃ c0 : Fin 5, c0 ≠ a0 ∧ c0 ≠ b0 ∧ p c0 ≠ c0 := by
        by_contra hall; push Not at hall
        have hp_swap : p = Equiv.swap a0 b0 := Equiv.ext fun i => by
          by_cases hia : i = a0
          · subst hia; simp [b0]
          · by_cases hib : i = b0
            · subst hib; simp [b0, hpa0]
            · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hall i hia hib
        rw [hp_swap, Equiv.Perm.sign_swap hne_ab] at hp_sign
        exact absurd hp_sign (by decide)
      rcases hother with ⟨c0, hca, hcb, hc0⟩
      set d0 := p c0
      have hdc : c0 ≠ d0 := hc0.symm
      have hda : d0 ≠ a0 := fun h => hcb (p.injective (h.trans hpa0.symm))
      have hdb : d0 ≠ b0 := fun h => hca (p.injective h)
      rcases pick_unused_one a0 b0 c0 d0 hne_ab hca.symm hda.symm hcb.symm hdb.symm hdc with
        ⟨e0, hea, heb, hec, hed⟩
      have hpd : p d0 = c0 := by
        have hcases := fin5_cases_five a0 b0 c0 d0 e0 (p d0)
          hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc hec.symm hed.symm
        rcases hcases with h | h | h | h | h
        · exact absurd (p.injective (h.trans hpa0.symm)) hdb
        · exact absurd (p.injective h) hda
        · exact h
        · exact absurd (p.injective h) hdc.symm
        · exfalso
          have hpe : p e0 = c0 := by
            have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
              hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc hec.symm hed.symm
            rcases hc2 with h2' | h2' | h2' | h2' | h2'
            · exact absurd (p.injective (h2'.trans hpa0.symm)) heb
            · exact absurd (p.injective h2') hea
            · exact h2'
            · exact absurd (p.injective h2') hec
            · exact absurd (p.injective (h2'.trans h.symm)) hed
          rcases perm5_of_tuple a0 b0 c0 d0 e0
            hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc hec.symm hed.symm with
            ⟨s, hs0, hs1, hs2, hs3, hs4⟩
          have heq : s⁻¹ * p * s = Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4) :=
            Equiv.ext fun i => s.injective <| by
              simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
              let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4)
              fin_cases i
              · change p (s 0) = s (t 0)
                rw [show t 0 = 1 by decide, hs0, hs1]
              · change p (s 1) = s (t 1)
                rw [show t 1 = 0 by decide, hs1, hs0, hpa0]
              · change p (s 2) = s (t 2)
                rw [show t 2 = 3 by decide, hs2, hs3]
              · change p (s 3) = s (t 3)
                rw [show t 3 = 4 by decide, hs3, hs4, h]
              · change p (s 4) = s (t 4)
                rw [show t 4 = 2 by decide, hs4, hs2, hpe]
          have hsg : Equiv.Perm.sign (s⁻¹ * p * s) = 1 := by
            simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hp_sign, Int.units_mul_self]
          rw [heq] at hsg; exact absurd hsg (by decide)
      have hpe : p e0 = e0 := by
        have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
          hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc hec.symm hed.symm
        rcases hc2 with h | h | h | h | h
        · exact absurd (p.injective (h.trans hpa0.symm)) heb
        · exact absurd (p.injective h) hea
        · exact absurd (p.injective (h.trans hpd.symm)) hed
        · exact absurd (p.injective h) hec
        · exact h
      rcases perm5_of_tuple a0 b0 c0 d0 e0
        hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc hec.symm hed.symm with
        ⟨s, hs0, hs1, hs2, hs3, hs4⟩
      refine ⟨s, Or.inr (Or.inl <| Equiv.ext fun i => s.injective ?_)⟩
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
      fin_cases i
      · change p (s 0) = s (t 0)
        rw [show t 0 = 1 by decide, hs0, hs1]
      · change p (s 1) = s (t 1)
        rw [show t 1 = 0 by decide, hs1, hs0, hpa0]
      · change p (s 2) = s (t 2)
        rw [show t 2 = 3 by decide, hs2, hs3]
      · change p (s 3) = s (t 3)
        rw [show t 3 = 2 by decide, hs3, hs2, hpd]
      · change p (s 4) = s (t 4)
        rw [show t 4 = 4 by decide, hs4, hpe]
    · push Not at h2
      rcases hmove with ⟨a0, ha0⟩
      set b0 := p a0
      have hne_ab : a0 ≠ b0 := ha0.symm
      set c0 := p b0
      have hca : c0 ≠ a0 := h2 a0 ha0
      have hcb : c0 ≠ b0 := fun h => hne_ab (p.injective h).symm
      by_cases hpc : p c0 = a0
      · rcases pick_unused_two a0 b0 c0 hne_ab hca.symm hcb.symm with
          ⟨d0, e0, hde, hda, hdb, hdc, hea, heb, hec⟩
        have hpd_mem : p d0 = d0 ∨ p d0 = e0 := by
          have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p d0)
            hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hde
          rcases hc2 with h | h | h | h | h
          · exact absurd (p.injective (h.trans hpc.symm)) hdc
          · exact absurd (p.injective h) hda
          · exact absurd (p.injective h) hdb
          · exact Or.inl h
          · exact Or.inr h
        have hpd : p d0 = d0 := by
          rcases hpd_mem with h | h
          · exact h
          · exfalso
            have hpe : p e0 = d0 := by
              have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
                hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hde
              rcases hc2 with h2' | h2' | h2' | h2' | h2'
              · exact absurd (p.injective (h2'.trans hpc.symm)) hec
              · exact absurd (p.injective h2') hea
              · exact absurd (p.injective h2') heb
              · exact h2'
              · exact absurd (p.injective (h2'.trans h.symm)) hde.symm
            exact h2 d0 (by rw [h]; exact hde.symm) (by rw [h, hpe])
        have hpe : p e0 = e0 := by
          have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
            hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hde
          rcases hc2 with h | h | h | h | h
          · exact absurd (p.injective (h.trans hpc.symm)) hec
          · exact absurd (p.injective h) hea
          · exact absurd (p.injective h) heb
          · exact absurd (p.injective (h.trans hpd.symm)) hde.symm
          · exact h
        rcases perm5_of_tuple a0 b0 c0 d0 e0
          hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hde with
          ⟨s, hs0, hs1, hs2, hs3, hs4⟩
        refine ⟨s, Or.inl <| Equiv.ext fun i => s.injective ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
        fin_cases i
        · change p (s 0) = s (t 0)
          rw [show t 0 = 1 by decide, hs0, hs1]
        · change p (s 1) = s (t 1)
          rw [show t 1 = 2 by decide, hs1, hs2]
        · change p (s 2) = s (t 2)
          rw [show t 2 = 0 by decide, hs2, hs0, hpc]
        · change p (s 3) = s (t 3)
          rw [show t 3 = 3 by decide, hs3, hpd]
        · change p (s 4) = s (t 4)
          rw [show t 4 = 4 by decide, hs4, hpe]
      · set d0 := p c0
        have hda : d0 ≠ a0 := hpc
        have hdb : d0 ≠ b0 := fun h => hca (p.injective h)
        have hdc : d0 ≠ c0 := fun h => hcb (p.injective h)
        rcases pick_unused_one a0 b0 c0 d0 hne_ab hca.symm hda.symm hcb.symm hdb.symm hdc.symm with
          ⟨e0, hea, heb, hec, hed⟩
        have hpd : p d0 = e0 := by
          have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p d0)
            hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hed.symm
          rcases hc2 with h | h | h | h | h
          · exfalso
            have hpe : p e0 = e0 := by
              have hc3 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
                hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hed.symm
              rcases hc3 with h3 | h3 | h3 | h3 | h3
              · exact absurd (p.injective (h3.trans h.symm)) hed
              · exact absurd (p.injective h3) hea
              · exact absurd (p.injective h3) heb
              · exact absurd (p.injective h3) hec
              · exact h3
            rcases perm5_of_tuple a0 b0 c0 d0 e0
              hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hed.symm with
              ⟨s, hs0, hs1, hs2, hs3, hs4⟩
            have heq : s⁻¹ * p * s = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :=
              Equiv.ext fun i => s.injective <| by
                simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
                fin_cases i
                · change p (s 0) = s (t 0)
                  rw [show t 0 = 1 by decide, hs0, hs1]
                · change p (s 1) = s (t 1)
                  rw [show t 1 = 2 by decide, hs1, hs2]
                · change p (s 2) = s (t 2)
                  rw [show t 2 = 3 by decide, hs2, hs3]
                · change p (s 3) = s (t 3)
                  rw [show t 3 = 0 by decide, hs3, hs0, h]
                · change p (s 4) = s (t 4)
                  rw [show t 4 = 4 by decide, hs4, hpe]
            have hsg : Equiv.Perm.sign (s⁻¹ * p * s) = 1 := by
              simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hp_sign, Int.units_mul_self]
            rw [heq] at hsg; exact absurd hsg (by decide)
          · exact absurd (p.injective h) hda
          · exact absurd (p.injective h) hdb
          · exact absurd (p.injective h) hdc
          · exact h
        have hpe : p e0 = a0 := by
          have hc2 := fin5_cases_five a0 b0 c0 d0 e0 (p e0)
            hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hed.symm
          rcases hc2 with h | h | h | h | h
          · exact h
          · exact absurd (p.injective h) hea
          · exact absurd (p.injective h) heb
          · exact absurd (p.injective h) hec
          · exact absurd (p.injective (h.trans hpd.symm)) hed
        rcases perm5_of_tuple a0 b0 c0 d0 e0
          hne_ab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hdc.symm hec.symm hed.symm with
          ⟨s, hs0, hs1, hs2, hs3, hs4⟩
        refine ⟨s, Or.inr (Or.inr <| Equiv.ext fun i => s.injective ?_)⟩
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        let t : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
        fin_cases i
        · change p (s 0) = s (t 0)
          rw [show t 0 = 1 by decide, hs0, hs1]
        · change p (s 1) = s (t 1)
          rw [show t 1 = 2 by decide, hs1, hs2]
        · change p (s 2) = s (t 2)
          rw [show t 2 = 3 by decide, hs2, hs3]
        · change p (s 3) = s (t 3)
          rw [show t 3 = 4 by decide, hs3, hs4, hpd]
        · change p (s 4) = s (t 4)
          rw [show t 4 = 0 by decide, hs4, hs0, hpe]
  rcases hconj with ⟨s, hs⟩
  have ha_sg : Equiv.Perm.sign a.val = 1 := a.property
  have hb_sg : Equiv.Perm.sign b.val = 1 := b.property
  have hqa : Equiv.Perm.sign (s⁻¹ * a.val * s) = 1 := by
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, ha_sg, Int.units_mul_self]
  have hrb : Equiv.Perm.sign (s⁻¹ * b.val * s) = 1 := by
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hb_sg, Int.units_mul_self]
  have hqac : (s⁻¹ * a.val * s) * (s⁻¹ * p * s) = (s⁻¹ * p * s) * (s⁻¹ * a.val * s) := by
    have : s⁻¹ * (a.val * p) * s = s⁻¹ * (p * a.val) * s := by rw [hax]
    simpa [mul_assoc] using this
  have hrbc : (s⁻¹ * b.val * s) * (s⁻¹ * p * s) = (s⁻¹ * p * s) * (s⁻¹ * b.val * s) := by
    have : s⁻¹ * (b.val * p) * s = s⁻¹ * (p * b.val) * s := by rw [hbx]
    simpa [mul_assoc] using this
  have hres := perm5_comm_rep (s⁻¹ * p * s) hs (s⁻¹ * a.val * s) (s⁻¹ * b.val * s)
    hqa hrb hqac hrbc
  apply Subtype.ext
  have : s * ((s⁻¹ * a.val * s) * (s⁻¹ * b.val * s)) * s⁻¹ =
         s * ((s⁻¹ * b.val * s) * (s⁻¹ * a.val * s)) * s⁻¹ := by rw [hres]
  simpa [mul_assoc] using this

lemma not_propP_a6 : ¬ PropP (alternatingGroup (Fin 6)) := by
  intro hP
  let x : alternatingGroup (Fin 6) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let y : alternatingGroup (Fin 6) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let z : alternatingGroup (Fin 6) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 4 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hnx : ∃ w : alternatingGroup (Fin 6), w * x ≠ x * w :=
    ⟨⟨Equiv.swap 0 2 * Equiv.swap 2 4, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by decide⟩
  have hny : ∃ w : alternatingGroup (Fin 6), w * y ≠ y * w :=
    ⟨⟨Equiv.swap 0 1 * Equiv.swap 4 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by decide⟩
  have hyx : y * x = x * y := by decide
  have hzx : z * x = x * z := by decide
  have hzy : z * y ≠ y * z := by decide
  exact hzy ((hP x y hnx hny hyx z).mpr hzx)

end OMA.P_mo_357453_c2

theorem OMA.solution : type_of% @OMA.S_mo_357453_c2.main := by
  refine ⟨⟨⟨⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩,
            OMA.P_mo_357453_c2.propP_dihedral 4 (by omega)⟩,
           ⟨⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩,
            OMA.P_mo_357453_c2.propP_quaternion 2 (by omega)⟩,
           OMA.P_mo_357453_c2.not_propP_sn⟩,
          OMA.P_mo_357453_c2.propP_iff_centralizer_comm,
          OMA.P_mo_357453_c2.propP_subgroup,
          OMA.P_mo_357453_c2.propP_of_card_quot_center_pq,
          OMA.P_mo_357453_c2.propP_of_card_prime_cube,
          OMA.P_mo_357453_c2.propP_of_card_quot_center_lt24,
          OMA.P_mo_357453_c2.propP_of_card_lt24,
          OMA.P_mo_357453_c2.not_propP_s4,
          OMA.P_mo_357453_c2.propP_dihedral,
          OMA.P_mo_357453_c2.propP_quaternion,
          OMA.P_mo_357453_c2.propP_gl2,
          OMA.P_mo_357453_c2.propP_sl2,
          ⟨OMA.P_mo_357453_c2.propP_a4,
           OMA.P_mo_357453_c2.propP_a5,
           OMA.P_mo_357453_c2.not_propP_a6⟩⟩
