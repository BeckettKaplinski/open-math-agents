import OMAStatements.S_mo_195893_c2

namespace Mo195893C2

open Polynomial

private lemma dvd_mul_cross {R : Type*} [CommRing R] {f s₁ s₂ t₁ t₂ : R}
    (hs : f = s₁ ^ 2 + s₂ ^ 2) (ht : f = t₁ ^ 2 + t₂ ^ 2) :
    f ∣ (s₁ * t₂ - s₂ * t₁) * (s₁ * t₂ + s₂ * t₁) := by
  refine ⟨s₁ ^ 2 - t₁ ^ 2, ?_⟩
  have h1 : s₂ ^ 2 = f - s₁ ^ 2 := by linear_combination -hs
  have h2 : t₂ ^ 2 = f - t₁ ^ 2 := by linear_combination -ht
  calc (s₁ * t₂ - s₂ * t₁) * (s₁ * t₂ + s₂ * t₁)
      = s₁ ^ 2 * t₂ ^ 2 - s₂ ^ 2 * t₁ ^ 2 := by ring
    _ = s₁ ^ 2 * (f - t₁ ^ 2) - (f - s₁ ^ 2) * t₁ ^ 2 := by rw [h1, h2]
    _ = f * (s₁ ^ 2 - t₁ ^ 2) := by ring

private lemma isCoprime_of_sum_sq {R : Type*} [CommRing R] {a b : R}
    (hab : IsCoprime a b) : IsCoprime a (a ^ 2 + b ^ 2) := by
  rcases hab.pow_right (n := 2) with ⟨x, y, hxy⟩
  refine ⟨x - y * a, y, ?_⟩
  linear_combination hxy

private lemma isCoprime_of_isUnit_left {R : Type*} [CommRing R] {u a : R}
    (hu : IsUnit u) : IsCoprime u a := by
  rcases hu with ⟨v, rfl⟩
  exact ⟨(v⁻¹ : Rˣ), 0, by simp⟩

private lemma isUnit_of_natDegree_eq_zero {K : Type*} [Field K] {p : Polynomial K}
    (hp : p ≠ 0) (hd : p.natDegree = 0) : IsUnit p :=
  isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp, hd]; rfl)

private lemma euler_poly_field (K : Type) [Field K] (f s₁ s₂ t₁ t₂ : Polynomial K)
    (hf : f ≠ 0) (hs : f = s₁ ^ 2 + s₂ ^ 2) (ht : f = t₁ ^ 2 + t₂ ^ 2)
    (hd1 : ¬ f ∣ s₁ * t₂ - s₂ * t₁) (hd2 : ¬ f ∣ s₁ * t₂ + s₂ * t₁) :
    f ∣ (s₁ * t₂ - s₂ * t₁) * (s₁ * t₂ + s₂ * t₁) ∧
    ∃ g₁ g₂ : Polynomial K,
      g₁ ∣ s₁ * t₂ - s₂ * t₁ ∧ g₁ ∣ f ∧
      (∀ h : Polynomial K, h ∣ s₁ * t₂ - s₂ * t₁ → h ∣ f → h ∣ g₁) ∧
      0 < g₁.natDegree ∧ g₁.natDegree < f.natDegree ∧
      g₂ ∣ s₁ * t₂ + s₂ * t₁ ∧ g₂ ∣ f ∧
      (∀ h : Polynomial K, h ∣ s₁ * t₂ + s₂ * t₁ → h ∣ f → h ∣ g₂) ∧
      0 < g₂.natDegree ∧ g₂.natDegree < f.natDegree ∧
      ((2 : K) ≠ 0 → IsCoprime s₁ s₂ → IsCoprime t₁ t₂ →
        IsCoprime g₁ g₂ ∧ Associated (g₁ * g₂) f) := by
  classical
  set d₁ := s₁ * t₂ - s₂ * t₁
  set d₂ := s₁ * t₂ + s₂ * t₁
  have hmul : f ∣ d₁ * d₂ := dvd_mul_cross hs ht
  set g₁ := EuclideanDomain.gcd d₁ f
  set g₂ := EuclideanDomain.gcd d₂ f
  have hg1_d : g₁ ∣ d₁ := EuclideanDomain.gcd_dvd_left d₁ f
  have hg1_f : g₁ ∣ f := EuclideanDomain.gcd_dvd_right d₁ f
  have hg1_max : ∀ h : Polynomial K, h ∣ d₁ → h ∣ f → h ∣ g₁ :=
    fun _ => EuclideanDomain.dvd_gcd
  have hg2_d : g₂ ∣ d₂ := EuclideanDomain.gcd_dvd_left d₂ f
  have hg2_f : g₂ ∣ f := EuclideanDomain.gcd_dvd_right d₂ f
  have hg2_max : ∀ h : Polynomial K, h ∣ d₂ → h ∣ f → h ∣ g₂ :=
    fun _ => EuclideanDomain.dvd_gcd
  have hg1_ne : g₁ ≠ 0 := by intro h0; rw [h0] at hg1_f; exact hf (zero_dvd_iff.mp hg1_f)
  have hg2_ne : g₂ ≠ 0 := by intro h0; rw [h0] at hg2_f; exact hf (zero_dvd_iff.mp hg2_f)
  have hcop_of_gcd_unit : ∀ a b : Polynomial K, IsUnit (EuclideanDomain.gcd a b) → IsCoprime a b := by
    intro a b hu
    have ha := EuclideanDomain.gcd_eq_gcd_ab a b
    rcases hu with ⟨u, hu'⟩
    refine ⟨EuclideanDomain.gcdA a b * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K),
      EuclideanDomain.gcdB a b * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K), ?_⟩
    have hmul' := congrArg (fun p => p * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K)) ha
    rw [← hu', Units.mul_inv] at hmul'
    linear_combination -hmul'
  have hdeg1_pos : 0 < g₁.natDegree := by
    by_contra hle
    have hu : IsUnit g₁ := isUnit_of_natDegree_eq_zero hg1_ne (by omega)
    exact hd2 ((hcop_of_gcd_unit d₁ f hu).symm.dvd_of_dvd_mul_left hmul)
  have hdeg2_pos : 0 < g₂.natDegree := by
    by_contra hle
    have hu : IsUnit g₂ := isUnit_of_natDegree_eq_zero hg2_ne (by omega)
    exact hd1 ((hcop_of_gcd_unit d₂ f hu).symm.dvd_of_dvd_mul_right hmul)
  have hdeg1_lt : g₁.natDegree < f.natDegree := by
    refine lt_of_le_of_ne (natDegree_le_of_dvd hg1_f hf) ?_
    intro heq
    rcases hg1_f with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf hq
    have hq_deg : q.natDegree = 0 := by
      have := natDegree_mul hg1_ne hq_ne
      rw [← hq] at this; omega
    rcases isUnit_of_natDegree_eq_zero hq_ne hq_deg with ⟨u, hu⟩
    have hf_dvd_g1 : f ∣ g₁ :=
      ⟨((u⁻¹ : (Polynomial K)ˣ) : Polynomial K), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hd1 (dvd_trans hf_dvd_g1 hg1_d)
  have hdeg2_lt : g₂.natDegree < f.natDegree := by
    refine lt_of_le_of_ne (natDegree_le_of_dvd hg2_f hf) ?_
    intro heq
    rcases hg2_f with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf hq
    have hq_deg : q.natDegree = 0 := by
      have := natDegree_mul hg2_ne hq_ne
      rw [← hq] at this; omega
    rcases isUnit_of_natDegree_eq_zero hq_ne hq_deg with ⟨u, hu⟩
    have hf_dvd_g2 : f ∣ g₂ :=
      ⟨((u⁻¹ : (Polynomial K)ˣ) : Polynomial K), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hd2 (dvd_trans hf_dvd_g2 hg2_d)
  refine ⟨hmul, g₁, g₂, hg1_d, hg1_f, hg1_max, hdeg1_pos, hdeg1_lt,
    hg2_d, hg2_f, hg2_max, hdeg2_pos, hdeg2_lt, ?_⟩
  intro h2 hcs hct
  have hcop_g : IsCoprime g₁ g₂ := by
    set g := EuclideanDomain.gcd g₁ g₂
    have hg_ne : g ≠ 0 := fun h0 => hg1_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_d1 : g ∣ d₁ := dvd_trans (EuclideanDomain.gcd_dvd_left g₁ g₂) hg1_d
    have hg_d2 : g ∣ d₂ := dvd_trans (EuclideanDomain.gcd_dvd_right g₁ g₂) hg2_d
    have hg_f : g ∣ f := dvd_trans (EuclideanDomain.gcd_dvd_left g₁ g₂) hg1_f
    have hu_c2 : IsUnit (C (2 : K)) := isUnit_C.mpr h2.isUnit
    have hg_s1t2 : g ∣ s₁ * t₂ := by
      have : g ∣ d₁ + d₂ := dvd_add hg_d1 hg_d2
      have hsum : d₁ + d₂ = C (2 : K) * (s₁ * t₂) := by
        simp only [d₁, d₂, map_ofNat]; ring
      rw [hsum] at this
      exact hu_c2.dvd_mul_left.mp this
    have hg_unit : IsUnit g := by
      by_contra hnu
      rcases WfDvdMonoid.exists_irreducible_factor hnu hg_ne with ⟨p, hp, hpg⟩
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
      have hp_f : p ∣ f := dvd_trans hpg hg_f
      have hp_s1t2 : p ∣ s₁ * t₂ := dvd_trans hpg hg_s1t2
      have hp_s1f : IsCoprime s₁ f := by rw [hs]; exact isCoprime_of_sum_sq hcs
      have hp_t2f : IsCoprime t₂ f := by
        rw [ht, add_comm]; exact isCoprime_of_sum_sq hct.symm
      rcases hp_prime.dvd_or_dvd hp_s1t2 with hps1 | hpt2
      · have hp1 : p ∣ 1 := by
          rcases hp_s1f with ⟨a, b, hab⟩
          have := dvd_add (dvd_mul_of_dvd_right hps1 a) (dvd_mul_of_dvd_right hp_f b)
          rwa [hab] at this
        exact hp.not_isUnit (isUnit_of_dvd_one hp1)
      · have hp1 : p ∣ 1 := by
          rcases hp_t2f with ⟨a, b, hab⟩
          have := dvd_add (dvd_mul_of_dvd_right hpt2 a) (dvd_mul_of_dvd_right hp_f b)
          rwa [hab] at this
        exact hp.not_isUnit (isUnit_of_dvd_one hp1)
    exact hcop_of_gcd_unit g₁ g₂ hg_unit
  refine ⟨hcop_g, ?_⟩
  have h1 : g₁ * g₂ ∣ f := hcop_g.mul_dvd hg1_f hg2_f
  have h2_dvd : f ∣ g₁ * g₂ := by
    have ha1 : g₁ = d₁ * EuclideanDomain.gcdA d₁ f + f * EuclideanDomain.gcdB d₁ f :=
      EuclideanDomain.gcd_eq_gcd_ab d₁ f
    have ha2 : g₂ = d₂ * EuclideanDomain.gcdA d₂ f + f * EuclideanDomain.gcdB d₂ f :=
      EuclideanDomain.gcd_eq_gcd_ab d₂ f
    have hprod : g₁ * g₂ = (d₁ * d₂) * (EuclideanDomain.gcdA d₁ f * EuclideanDomain.gcdA d₂ f) +
        f * (d₁ * EuclideanDomain.gcdA d₁ f * EuclideanDomain.gcdB d₂ f +
             EuclideanDomain.gcdB d₁ f * d₂ * EuclideanDomain.gcdA d₂ f +
             f * EuclideanDomain.gcdB d₁ f * EuclideanDomain.gcdB d₂ f) := by
      rw [ha1, ha2]; ring
    rw [hprod]
    exact dvd_add (dvd_mul_of_dvd_left hmul _) (dvd_mul_right _ _)
  exact associated_of_dvd_dvd h1 h2_dvd

private lemma mod_sqrt_bridge (K : Type) [Field K] (f s₁ s₂ t₁ t₂ u v : Polynomial K)
    (hs : f = s₁ ^ 2 + s₂ ^ 2) (ht : f = t₁ ^ 2 + t₂ ^ 2)
    (hu : f ∣ s₂ * u - 1) (hv : f ∣ t₂ * v - 1) :
    f ∣ (s₁ * u) ^ 2 + 1 ∧ f ∣ (t₁ * v) ^ 2 + 1 ∧
    ∀ h : Polynomial K,
      (h ∣ s₁ * u - t₁ * v ∧ h ∣ f) ↔ (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ f) := by
  have hsq1 : f ∣ (s₁ * u) ^ 2 + 1 := by
    have heq : (s₁ * u) ^ 2 + 1 = f * u ^ 2 - (s₂ * u - 1) * (s₂ * u + 1) := by
      rw [hs]; ring
    rw [heq]
    exact dvd_sub (dvd_mul_right f _) (dvd_mul_of_dvd_left hu _)
  have hsq2 : f ∣ (t₁ * v) ^ 2 + 1 := by
    have heq : (t₁ * v) ^ 2 + 1 = f * v ^ 2 - (t₂ * v - 1) * (t₂ * v + 1) := by
      rw [ht]; ring
    rw [heq]
    exact dvd_sub (dvd_mul_right f _) (dvd_mul_of_dvd_left hv _)
  refine ⟨hsq1, hsq2, ?_⟩
  intro h; constructor
  · rintro ⟨hd, hf⟩
    have heq : s₁ * t₂ - s₂ * t₁ =
        s₂ * t₂ * (s₁ * u - t₁ * v) - s₁ * t₂ * (s₂ * u - 1) + s₂ * t₁ * (t₂ * v - 1) := by
      ring
    rw [heq]
    exact ⟨dvd_add (dvd_sub (dvd_mul_of_dvd_right hd _)
        (dvd_mul_of_dvd_right (dvd_trans hf hu) _))
        (dvd_mul_of_dvd_right (dvd_trans hf hv) _), hf⟩
  · rintro ⟨hd, hf⟩
    have heq : s₁ * u - t₁ * v =
        u * v * (s₁ * t₂ - s₂ * t₁) - s₁ * u * (t₂ * v - 1) + t₁ * v * (s₂ * u - 1) := by
      ring
    rw [heq]
    exact ⟨dvd_add (dvd_sub (dvd_mul_of_dvd_right hd _)
        (dvd_mul_of_dvd_right (dvd_trans hf hv) _))
        (dvd_mul_of_dvd_right (dvd_trans hf hu) _), hf⟩

private lemma bf_poly_field (K : Type) [Field K] (a₁ a₂ b₁ b₂ : Polynomial K)
    (h2 : (2 : K) ≠ 0) (ha : IsCoprime a₁ a₂) (hb : IsCoprime b₁ b₂)
    (hpa : 0 < (a₁ ^ 2 + a₂ ^ 2).natDegree) (hqb : 0 < (b₁ ^ 2 + b₂ ^ 2).natDegree) :
    let p := a₁ ^ 2 + a₂ ^ 2
    let q := b₁ ^ 2 + b₂ ^ 2
    let s₁ := a₁ * b₁ - a₂ * b₂
    let s₂ := a₁ * b₂ + a₂ * b₁
    let t₁ := a₁ * b₁ + a₂ * b₂
    let t₂ := a₁ * b₂ - a₂ * b₁
    p * q = s₁ ^ 2 + s₂ ^ 2 ∧ p * q = t₁ ^ 2 + t₂ ^ 2 ∧
    s₁ * t₂ - s₂ * t₁ = -2 * a₁ * a₂ * q ∧
    s₁ * t₂ + s₂ * t₁ = 2 * b₁ * b₂ * p ∧
    ¬ p * q ∣ s₁ * t₂ - s₂ * t₁ ∧ ¬ p * q ∣ s₁ * t₂ + s₂ * t₁ ∧
    (∀ h : Polynomial K, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ q) ∧
    (∀ h : Polynomial K, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ p) := by
  dsimp only
  set p := a₁ ^ 2 + a₂ ^ 2
  set q := b₁ ^ 2 + b₂ ^ 2
  set s₁ := a₁ * b₁ - a₂ * b₂
  set s₂ := a₁ * b₂ + a₂ * b₁
  set t₁ := a₁ * b₁ + a₂ * b₂
  set t₂ := a₁ * b₂ - a₂ * b₁
  have hs_id : p * q = s₁ ^ 2 + s₂ ^ 2 := by simp only [p, q, s₁, s₂]; ring
  have ht_id : p * q = t₁ ^ 2 + t₂ ^ 2 := by simp only [p, q, t₁, t₂]; ring
  have hd1_id : s₁ * t₂ - s₂ * t₁ = -2 * a₁ * a₂ * q := by simp only [q, s₁, s₂, t₁, t₂]; ring
  have hd2_id : s₁ * t₂ + s₂ * t₁ = 2 * b₁ * b₂ * p := by simp only [p, s₁, s₂, t₁, t₂]; ring
  have h2u : IsUnit (-2 : Polynomial K) := by
    have : (-2 : Polynomial K) = C (-2 : K) := by rw [map_neg, map_ofNat]
    rw [this]; exact isUnit_C.mpr (neg_ne_zero.mpr h2).isUnit
  have h2pu : IsUnit (2 : Polynomial K) := by
    have : (2 : Polynomial K) = C (2 : K) := by rw [map_ofNat]
    rw [this]; exact isUnit_C.mpr h2.isUnit
  have hcop1 : IsCoprime (-2 * a₁ * a₂) p := by
    have hc1 : IsCoprime a₁ p := isCoprime_of_sum_sq ha
    have hc2 : IsCoprime a₂ p := by
      have : p = a₂ ^ 2 + a₁ ^ 2 := add_comm _ _
      rw [this]; exact isCoprime_of_sum_sq ha.symm
    have hcn2 : IsCoprime (-2 : Polynomial K) p := isCoprime_of_isUnit_left h2u
    exact (hcn2.mul_left hc1).mul_left hc2
  have hcop2 : IsCoprime (2 * b₁ * b₂) q := by
    have hc1 : IsCoprime b₁ q := isCoprime_of_sum_sq hb
    have hc2 : IsCoprime b₂ q := by
      have : q = b₂ ^ 2 + b₁ ^ 2 := add_comm _ _
      rw [this]; exact isCoprime_of_sum_sq hb.symm
    have hc2p : IsCoprime (2 : Polynomial K) q := isCoprime_of_isUnit_left h2pu
    exact (hc2p.mul_left hc1).mul_left hc2
  have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hpa; simp at hpa
  have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hqb; simp at hqb
  have hndvd1 : ¬ p * q ∣ s₁ * t₂ - s₂ * t₁ := by
    rw [hd1_id]; intro hd
    have hpd : p ∣ -2 * a₁ * a₂ := (mul_dvd_mul_iff_right hq_ne).mp hd
    have hp1 : p ∣ 1 := by
      rcases hcop1 with ⟨u, v, huv⟩
      have := dvd_add (dvd_mul_of_dvd_right hpd u) (dvd_mul_right p v)
      rwa [mul_comm p v, huv] at this
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hp1)
    omega
  have hndvd2 : ¬ p * q ∣ s₁ * t₂ + s₂ * t₁ := by
    rw [hd2_id]; intro hd
    rw [mul_comm p q] at hd
    have hqd : q ∣ 2 * b₁ * b₂ := (mul_dvd_mul_iff_right hp_ne).mp hd
    have hq1 : q ∣ 1 := by
      rcases hcop2 with ⟨u, v, huv⟩
      have := dvd_add (dvd_mul_of_dvd_right hqd u) (dvd_mul_right q v)
      rwa [mul_comm q v, huv] at this
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hq1)
    omega
  have hdiv1 : ∀ h : Polynomial K, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ q := by
    intro h; rw [hd1_id]; constructor
    · rintro ⟨h1, h2'⟩
      rcases hcop1 with ⟨u, v, huv⟩
      have hlin : q = u * (-2 * a₁ * a₂ * q) + v * (p * q) := by linear_combination -q * huv
      rw [hlin]
      exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2' v)
    · intro hq'; exact ⟨dvd_mul_of_dvd_right hq' _, dvd_mul_of_dvd_right hq' _⟩
  have hdiv2 : ∀ h : Polynomial K, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ p := by
    intro h; rw [hd2_id]; constructor
    · rintro ⟨h1, h2'⟩
      rcases hcop2 with ⟨u, v, huv⟩
      have hlin : p = u * (2 * b₁ * b₂ * p) + v * (p * q) := by linear_combination -p * huv
      rw [hlin]
      exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2' v)
    · intro hp'; exact ⟨dvd_mul_of_dvd_right hp' _, dvd_mul_of_dvd_left hp' _⟩
  exact ⟨hs_id, ht_id, hd1_id, hd2_id, hndvd1, hndvd2, hdiv1, hdiv2⟩

private abbrev Qi : Type := QuadraticAlgebra ℚ (-1) 0

private noncomputable def qiInv (z : Qi) : Qi :=
  ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩

private noncomputable instance instFieldQi : Field Qi :=
  { (inferInstance : CommRing Qi) with
    inv := qiInv
    div := fun a b => a * qiInv b
    div_eq_mul_inv := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, by
      intro h; have := congrArg QuadraticAlgebra.re h
      rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.re_one] at this; norm_num at this⟩
    mul_inv_cancel := by
      intro z hz
      have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
        intro h0; apply hz
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_zero]; nlinarith
        · rw [QuadraticAlgebra.im_zero]; nlinarith
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_one]; dsimp [qiInv]; field_simp [hn]
      · rw [QuadraticAlgebra.im_one]; dsimp [qiInv]; field_simp [hn]; ring
    inv_zero := by
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_zero]; simp [qiInv]
      · rw [QuadraticAlgebra.im_zero]; simp [qiInv]
    nnratCast := fun q => ⟨(q : ℚ), 0⟩
    nnratCast_def := by
      intro q
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      apply QuadraticAlgebra.ext
      · change (q : ℚ) = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 + 0 ^ 2)) + -1 * 0 * _
        rw [NNRat.cast_def]; simp only [mul_zero, zero_mul, add_zero]; field_simp [hd]; ring
      · change (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) ^ 2 + 0 ^ 2)) + 0 * _ + 0 * 0 * _
        ring
    ratCast := fun q => ⟨q, 0⟩
    ratCast_def := by
      intro q
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      apply QuadraticAlgebra.ext
      · change q = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 + 0 ^ 2)) + -1 * 0 * _
        simp only [mul_zero, zero_mul, add_zero]
        calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
          _ = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 + 0 ^ 2)) := by field_simp [hd]; ring
      · change (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) ^ 2 + 0 ^ 2)) + 0 * _ + 0 * 0 * _
        ring
    nnqsmul := fun q z => ⟨(q : ℚ) * z.re, (q : ℚ) * z.im⟩
    nnqsmul_def := by
      intro q z
      apply QuadraticAlgebra.ext
      · change (q : ℚ) * z.re = (q : ℚ) * z.re + -1 * 0 * z.im; ring
      · change (q : ℚ) * z.im = (q : ℚ) * z.im + 0 * z.re + 0 * 0 * z.im; ring
    qsmul := fun q z => ⟨q * z.re, q * z.im⟩
    qsmul_def := by
      intro q z
      apply QuadraticAlgebra.ext
      · change q * z.re = q * z.re + -1 * 0 * z.im; ring
      · change q * z.im = q * z.im + 0 * z.re + 0 * 0 * z.im; ring }

private def ratToQi : ℚ →+* Qi where
  toFun q := ⟨q, 0⟩
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp

private def giToQiHom : GaussianInt →+* Qi where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp

private def qiStarHom : Qi →+* Qi where
  toFun z := star z
  map_one' := star_one Qi
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
    · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.im_mul]; ring
  map_zero' := star_zero Qi
  map_add' x y := star_add x y

private lemma unique_int_poly (f s₁ s₂ t₁ t₂ : Polynomial ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ¬ Polynomial.C (p : ℤ) ∣ f)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hs : f = s₁ ^ 2 + s₂ ^ 2) (ht : f = t₁ ^ 2 + t₂ ^ 2) :
    ((t₁ = s₁ ∨ t₁ = -s₁) ∧ (t₂ = s₂ ∨ t₂ = -s₂)) ∨
    ((t₁ = s₂ ∨ t₁ = -s₂) ∧ (t₂ = s₁ ∨ t₂ = -s₁)) := by
  let intToGi : ℤ →+* GaussianInt :=
    { toFun := fun z => ⟨z, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply Zsqrtd.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply Zsqrtd.ext <;> simp }
  let uG : Polynomial GaussianInt := s₁.map intToGi + C ⟨0, 1⟩ * s₂.map intToGi
  let uGc : Polynomial GaussianInt := s₁.map intToGi - C ⟨0, 1⟩ * s₂.map intToGi
  let vG : Polynomial GaussianInt := t₁.map intToGi + C ⟨0, 1⟩ * t₂.map intToGi
  let vGc : Polynomial GaussianInt := t₁.map intToGi - C ⟨0, 1⟩ * t₂.map intToGi
  let u : Polynomial Qi := uG.map giToQiHom
  let uc : Polynomial Qi := uGc.map giToQiHom
  let v : Polynomial Qi := vG.map giToQiHom
  let vc : Polynomial Qi := vGc.map giToQiHom
  have hfg_u : uG * uGc = f.map intToGi := by
    simp only [uG, uGc, hs, Polynomial.map_add, Polynomial.map_pow]
    have hi : (C (⟨0, 1⟩ : GaussianInt)) ^ 2 = -1 := by
      rw [← map_pow]
      have : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
      rw [this, map_neg, map_one]
    linear_combination -hi * (s₂.map intToGi) ^ 2
  have hfg_v : vG * vGc = f.map intToGi := by
    simp only [vG, vGc, ht, Polynomial.map_add, Polynomial.map_pow]
    have hi : (C (⟨0, 1⟩ : GaussianInt)) ^ 2 = -1 := by
      rw [← map_pow]
      have : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
      rw [this, map_neg, map_one]
    linear_combination -hi * (t₂.map intToGi) ^ 2
  have hf_map_eq : (f.map (Int.castRingHom ℚ)).map ratToQi =
      (f.map intToGi).map giToQiHom := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
  have hu_prod : u * uc = (f.map (Int.castRingHom ℚ)).map ratToQi := by
    rw [hf_map_eq, ← hfg_u]; exact (Polynomial.map_mul giToQiHom).symm
  have hv_prod : v * vc = (f.map (Int.castRingHom ℚ)).map ratToQi := by
    rw [hf_map_eq, ← hfg_v]; exact (Polynomial.map_mul giToQiHom).symm
  have hstar_comp : qiStarHom.comp qiStarHom = RingHom.id Qi := by
    apply RingHom.ext; intro z
    apply QuadraticAlgebra.ext <;> simp [qiStarHom]
  have hcomp_int : (qiStarHom.comp giToQiHom).comp intToGi = giToQiHom.comp intToGi := by
    apply RingHom.ext; intro n
    apply QuadraticAlgebra.ext <;>
      simp [qiStarHom, giToQiHom, intToGi]
  have hcomp_int' : ∀ p : Polynomial ℤ,
      ((p.map intToGi).map giToQiHom).map qiStarHom = (p.map intToGi).map giToQiHom := by
    intro p
    rw [Polynomial.map_map, Polynomial.map_map, hcomp_int, ← Polynomial.map_map]
  have hi_star : qiStarHom (giToQiHom ⟨0, 1⟩) = -giToQiHom ⟨0, 1⟩ := by
    apply QuadraticAlgebra.ext <;>
      simp [qiStarHom, giToQiHom]
  have hstar_u : u.map qiStarHom = uc := by
    simp only [u, uc, uG, uGc, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_C,
      hcomp_int', hi_star, map_neg]
    ring
  have hstar_uc : uc.map qiStarHom = u := by
    rw [← hstar_u, Polynomial.map_map, hstar_comp, Polynomial.map_id]
  have hstar_v : v.map qiStarHom = vc := by
    simp only [v, vc, vG, vGc, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_C,
      hcomp_int', hi_star, map_neg]
    ring
  have hfq_ne : f.map (Int.castRingHom ℚ) ≠ 0 := hf_irr.ne_zero
  have hf_deg_pos : 0 < (f.map (Int.castRingHom ℚ)).natDegree := by
    by_contra hle
    exact hf_irr.not_isUnit (isUnit_of_natDegree_eq_zero hfq_ne (by omega))
  have hrat_inj : Function.Injective ratToQi := by
    intro x y hxy; exact congrArg QuadraticAlgebra.re hxy
  have hfq_qi_ne : (f.map (Int.castRingHom ℚ)).map ratToQi ≠ 0 :=
    Polynomial.map_ne_zero hfq_ne
  have hstar_inj : Function.Injective qiStarHom := by
    intro x y hxy
    have h1 := congrArg qiStarHom hxy
    simpa [qiStarHom, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] using h1
  have hstar_deg : ∀ p : Polynomial Qi, (p.map qiStarHom).natDegree = p.natDegree :=
    fun p => natDegree_map_eq_of_injective hstar_inj p
  have hdeg_f_eq : (f.map (Int.castRingHom ℚ)).natDegree =
      ((f.map (Int.castRingHom ℚ)).map ratToQi).natDegree :=
    (natDegree_map_eq_of_injective hrat_inj _).symm
  have hnorm_real : ∀ a : Polynomial Qi,
      ∃ r : Polynomial ℚ, r.map ratToQi = a * a.map qiStarHom := by
    intro a
    let q := a * a.map qiStarHom
    have hfix : q.map qiStarHom = q := by
      simp only [q, Polynomial.map_mul, Polynomial.map_map, hstar_comp, Polynomial.map_id, mul_comm]
    have hq_re : ∀ n, (q.coeff n).im = 0 := by
      intro n
      have hcoeff : (q.map qiStarHom).coeff n = q.coeff n := by rw [hfix]
      rw [coeff_map] at hcoeff
      have := congrArg QuadraticAlgebra.im hcoeff
      simp only [qiStarHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_star] at this
      linarith
    refine ⟨∑ n ∈ q.support, C (q.coeff n).re * X ^ n, ?_⟩
    apply Polynomial.ext; intro n
    rw [coeff_map, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_support_iff, ne_eq]
    by_cases hn : q.coeff n = 0
    · rw [if_neg (by simp [hn])]
      have h0 : (a * a.map qiStarHom).coeff n = 0 := hn
      rw [h0]; rfl
    · rw [if_pos hn]
      apply QuadraticAlgebra.ext
      · rfl
      · exact (hq_re n).symm
  have h_irr_of_star : ∀ p pc : Polynomial Qi,
      p.map qiStarHom = pc →
      p * pc = (f.map (Int.castRingHom ℚ)).map ratToQi →
      Irreducible p := by
    intro p pc hst hprod
    have hp_ne : p ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hfq_qi_ne hprod.symm
    have hpc_ne : pc ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hfq_qi_ne hprod.symm
    have hp_deg : 0 < p.natDegree := by
      have := natDegree_mul hp_ne hpc_ne
      rw [hprod, ← hdeg_f_eq, ← hst, hstar_deg] at this; omega
    refine ⟨?_, ?_⟩
    · intro hup; have := natDegree_eq_zero_of_isUnit hup; omega
    · intro a b hab
      have ha_ne : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hp_ne hab
      have hb_ne : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hp_ne hab
      rcases hnorm_real a with ⟨r, hr⟩
      rcases hnorm_real b with ⟨s, hs'⟩
      have hfac_qi : (r * s).map ratToQi = (f.map (Int.castRingHom ℚ)).map ratToQi := by
        rw [Polynomial.map_mul, hr, hs', ← hprod, ← hst, hab, Polynomial.map_mul]; ring
      have hfac : f.map (Int.castRingHom ℚ) = r * s :=
        (Polynomial.map_injective ratToQi hrat_inj hfac_qi).symm
      rcases hf_irr.isUnit_or_isUnit hfac with hru | hsu
      · left
        have hr_deg : r.natDegree = 0 := natDegree_eq_zero_of_isUnit hru
        have ha_deg : a.natDegree = 0 := by
          have ha_s_ne : a.map qiStarHom ≠ 0 := fun h0 =>
            ha_ne (Polynomial.map_injective qiStarHom hstar_inj (by simpa using h0))
          have := natDegree_mul ha_ne ha_s_ne
          rw [← hr, natDegree_map_eq_of_injective hrat_inj, hr_deg, hstar_deg] at this; omega
        exact isUnit_of_natDegree_eq_zero ha_ne ha_deg
      · right
        have hs_deg : s.natDegree = 0 := natDegree_eq_zero_of_isUnit hsu
        have hb_deg : b.natDegree = 0 := by
          have hb_s_ne : b.map qiStarHom ≠ 0 := fun h0 =>
            hb_ne (Polynomial.map_injective qiStarHom hstar_inj (by simpa using h0))
          have := natDegree_mul hb_ne hb_s_ne
          rw [← hs', natDegree_map_eq_of_injective hrat_inj, hs_deg, hstar_deg] at this; omega
        exact isUnit_of_natDegree_eq_zero hb_ne hb_deg
  have hu_irr : Irreducible u := h_irr_of_star u uc hstar_u hu_prod
  have huc_irr : Irreducible uc := h_irr_of_star uc u hstar_uc (by rw [mul_comm, hu_prod])
  have hv_irr : Irreducible v := h_irr_of_star v vc hstar_v hv_prod
  have hv_prime : Prime v := UniqueFactorizationMonoid.irreducible_iff_prime.mp hv_irr
  have h_case : ∀ wG wcG : Polynomial GaussianInt,
      wG * wcG = f.map intToGi →
      (wG.map giToQiHom).map qiStarHom = wcG.map giToQiHom →
      Irreducible (wG.map giToQiHom) →
      v ∣ wG.map giToQiHom →
      ∃ e : GaussianInt, e.norm = 1 ∧ vG = C e * wG := by
    intro wG wcG hwprod hw_star hw_irr hdvd
    have hassoc : Associated v (wG.map giToQiHom) :=
      associated_of_dvd_dvd hdvd (by
        rcases hdvd with ⟨q, hq⟩
        rcases hw_irr.isUnit_or_isUnit hq with hvu | hqu
        · exact absurd hvu hv_irr.not_isUnit
        · rcases hqu with ⟨qu, hqu'⟩
          exact ⟨((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi),
            by rw [hq, ← hqu', mul_assoc, Units.mul_inv, mul_one]⟩)
    rcases hassoc with ⟨qu, hqu⟩
    have hqu_deg : ((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi).natDegree = 0 :=
      natDegree_eq_zero_of_isUnit qu⁻¹.isUnit
    have hqu_c : ((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi) =
        C (((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi).coeff 0) :=
      eq_C_of_natDegree_eq_zero hqu_deg
    set c : Qi := ((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi).coeff 0
    have hv_eq : v = C c * wG.map giToQiHom := by
      calc v = v * 1 := (mul_one v).symm
        _ = v * ((qu : Polynomial Qi) * ((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi)) := by
              rw [Units.mul_inv]
        _ = ((qu⁻¹ : (Polynomial Qi)ˣ) : Polynomial Qi) * (v * (qu : Polynomial Qi)) := by ring
        _ = C c * wG.map giToQiHom := by rw [hqu, hqu_c]
    let d : ℤ := (c.re.den * c.im.den : ℕ)
    let r : ℤ := c.re.num * c.im.den
    let s : ℤ := c.im.num * c.re.den
    have hc_frac : (⟨(d : ℚ), 0⟩ : Qi) * c = ⟨(r : ℚ), (s : ℚ)⟩ := by
      apply QuadraticAlgebra.ext
      · change (d : ℚ) * c.re + -1 * 0 * c.im = (r : ℚ)
        dsimp [d, r]; push_cast; simp only [mul_zero, zero_mul, add_zero]
        calc (c.re.den : ℚ) * c.im.den * c.re
            = c.re * c.re.den * c.im.den := by ring
          _ = c.re.num * c.im.den := by rw [Rat.mul_den_eq_num]
      · change (d : ℚ) * c.im + 0 * c.re + 0 * 0 * c.im = (s : ℚ)
        dsimp [d, s]; push_cast; simp only [mul_zero, zero_mul, add_zero]
        calc (c.re.den : ℚ) * c.im.den * c.im
            = c.im * c.im.den * c.re.den := by ring
          _ = c.im.num * c.re.den := by rw [Rat.mul_den_eq_num]
    let α₀ : GaussianInt := ⟨r, s⟩
    let β₀ : GaussianInt := ⟨d, 0⟩
    have hβ₀_ne : β₀ ≠ 0 := by
      have hd_pos : 0 < c.re.den * c.im.den := Nat.mul_pos c.re.pos c.im.pos
      intro h0; have := congrArg Zsqrtd.re h0; dsimp [β₀, d] at this; omega
    let g := EuclideanDomain.gcd α₀ β₀
    have hg_ne : g ≠ 0 := fun h0 => hβ₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    rcases EuclideanDomain.gcd_dvd_left α₀ β₀ with ⟨α, hα⟩
    rcases EuclideanDomain.gcd_dvd_right α₀ β₀ with ⟨β, hβ⟩
    have hβ_ne : β ≠ 0 := by intro h0; rw [h0, mul_zero] at hβ; exact hβ₀_ne hβ
    have hcop_αβ : ∀ π : GaussianInt, Prime π → π ∣ α → π ∣ β → False := by
      intro π hπ hπα hπβ
      have hgπ1 : π * g ∣ α₀ := by rw [hα, mul_comm g α]; exact mul_dvd_mul_right hπα g
      have hgπ2 : π * g ∣ β₀ := by rw [hβ, mul_comm g β]; exact mul_dvd_mul_right hπβ g
      rcases EuclideanDomain.dvd_gcd hgπ1 hgπ2 with ⟨k, hk⟩
      have h1 : π ∣ 1 := ⟨k, (mul_left_cancel₀ hg_ne (by
        calc g * (π * k) = π * g * k := by ring
          _ = g := hk.symm
          _ = g * 1 := (mul_one g).symm)).symm⟩
      exact hπ.not_isUnit (isUnit_of_dvd_one h1)
    have hgi_inj : Function.Injective giToQiHom := by
      intro x y hxy; apply Zsqrtd.ext
      · have : (x.re : ℚ) = (y.re : ℚ) := congrArg QuadraticAlgebra.re hxy
        exact_mod_cast this
      · have : (x.im : ℚ) = (y.im : ℚ) := congrArg QuadraticAlgebra.im hxy
        exact_mod_cast this
    have hrel_qi : C (giToQiHom β) * v = C (giToQiHom α) * wG.map giToQiHom := by
      have hgqi_ne : giToQiHom g ≠ 0 := fun h0 => hg_ne (hgi_inj (by simpa using h0))
      have hrel0 : C (giToQiHom β₀) * v = C (giToQiHom α₀) * wG.map giToQiHom := by
        rw [hv_eq, ← mul_assoc, ← map_mul]; congr 1
        exact congrArg C hc_frac
      rw [show α₀ = g * α from hα, show β₀ = g * β from hβ] at hrel0
      have hrel0' : C (giToQiHom g) * (C (giToQiHom β) * v) =
          C (giToQiHom g) * (C (giToQiHom α) * wG.map giToQiHom) := by
        simp only [map_mul] at hrel0
        calc C (giToQiHom g) * (C (giToQiHom β) * v)
            = C (giToQiHom g) * C (giToQiHom β) * v := (mul_assoc _ _ _).symm
          _ = C (giToQiHom g) * C (giToQiHom α) * wG.map giToQiHom := hrel0
          _ = C (giToQiHom g) * (C (giToQiHom α) * wG.map giToQiHom) := mul_assoc _ _ _
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hgqi_ne) hrel0'
    have hrel : C β * vG = C α * wG := by
      apply Polynomial.map_injective giToQiHom hgi_inj
      simpa only [Polynomial.map_mul, map_C] using hrel_qi
    have hnorm_eq : α.norm = β.norm := by
      have hstar_rel : C (giToQiHom (star β)) * vc =
          C (giToQiHom (star α)) * wcG.map giToQiHom := by
        have hst := congrArg (Polynomial.map qiStarHom) hrel_qi
        simp only [Polynomial.map_mul, map_C, hstar_v, hw_star] at hst
        have hsb : qiStarHom (giToQiHom β) = giToQiHom (star β) := by
          apply QuadraticAlgebra.ext <;>
            simp [qiStarHom, giToQiHom]
        have hsa : qiStarHom (giToQiHom α) = giToQiHom (star α) := by
          apply QuadraticAlgebra.ext <;>
            simp [qiStarHom, giToQiHom]
        rwa [hsb, hsa] at hst
      have hw_prod_qi : wG.map giToQiHom * wcG.map giToQiHom =
          (f.map (Int.castRingHom ℚ)).map ratToQi := by
        rw [← Polynomial.map_mul, hwprod, hf_map_eq]
      have hmul_eq : C (giToQiHom (β * star β)) * (v * vc) =
          C (giToQiHom (α * star α)) * (wG.map giToQiHom * wcG.map giToQiHom) := by
        calc C (giToQiHom (β * star β)) * (v * vc)
            = (C (giToQiHom β) * v) * (C (giToQiHom (star β)) * vc) := by
                simp only [map_mul]; ring
          _ = (C (giToQiHom α) * wG.map giToQiHom) *
              (C (giToQiHom (star α)) * wcG.map giToQiHom) := by rw [hrel_qi, hstar_rel]
          _ = C (giToQiHom (α * star α)) * (wG.map giToQiHom * wcG.map giToQiHom) := by
                simp only [map_mul]; ring
      rw [hv_prod, hw_prod_qi] at hmul_eq
      have heq_gi : β * star β = α * star α :=
        hgi_inj (Polynomial.C_injective (mul_right_cancel₀ hfq_qi_ne hmul_eq))
      have hre := congrArg Zsqrtd.re heq_gi
      simpa [Zsqrtd.norm_def, mul_comm] using hre.symm
    have hβ_unit : IsUnit β := by
      by_contra hnu
      rcases WfDvdMonoid.exists_irreducible_factor hnu hβ_ne with ⟨π, hπ_irr, hπβ⟩
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      have hπα : ¬ π ∣ α := fun h => hcop_αβ π hπ_prime h hπβ
      have hπ_wG : ∀ n : ℕ, π ∣ wG.coeff n := by
        intro n
        have hc := congrArg (fun p => p.coeff n) hrel
        simp only [coeff_C_mul] at hc
        have hd : π ∣ α * wG.coeff n := by rw [← hc]; exact dvd_mul_of_dvd_left hπβ _
        exact (hπ_prime.dvd_or_dvd hd).resolve_left hπα
      have hπ_f : ∀ n : ℕ, π ∣ (f.map intToGi).coeff n := by
        intro n
        have hcw : C π ∣ wG := by
          refine ⟨∑ k ∈ wG.support, C (wG.coeff k / π) * X ^ k, ?_⟩
          apply Polynomial.ext; intro k
          rw [coeff_C_mul, finsetSum_coeff]
          simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, mem_support_iff, ne_eq]
          by_cases hk : wG.coeff k = 0
          · rw [if_neg (by simp [hk]), hk]
          · rw [if_pos hk]
            exact (EuclideanDomain.mul_div_cancel' hπ_prime.ne_zero (hπ_wG k)).symm
        have hcf : C π ∣ f.map intToGi := by rw [← hwprod]; exact dvd_mul_of_dvd_left hcw _
        rcases hcf with ⟨q, hq⟩
        rw [hq, coeff_C_mul]; exact dvd_mul_right _ _
      have hπ_norm_ne1 : π.norm.natAbs ≠ 1 :=
        fun h1 => hπ_irr.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
      rcases Nat.exists_prime_and_dvd hπ_norm_ne1 with ⟨p, hp, hp_norm⟩
      have hp_f : Polynomial.C (p : ℤ) ∣ f := by
        refine ⟨∑ k ∈ f.support, Polynomial.C (f.coeff k / (p : ℤ)) * X ^ k, ?_⟩
        ext k
        rw [coeff_C_mul, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, mem_support_iff, ne_eq]
        by_cases hk : f.coeff k = 0
        · rw [if_neg (by simp [hk]), hk]
        · rw [if_pos hk]
          have hπk : π ∣ intToGi (f.coeff k) := by simpa [coeff_map] using hπ_f k
          rcases hπk with ⟨z, hz⟩
          have hndvd : π.norm ∣ (f.coeff k) ^ 2 := by
            refine ⟨z.norm, ?_⟩
            have hzn := congrArg Zsqrtd.norm hz
            rw [Zsqrtd.norm_mul] at hzn
            simpa [intToGi, Zsqrtd.norm_def, pow_two] using hzn
          have hpdvd_sq : (p : ℤ) ∣ (f.coeff k) ^ 2 :=
            dvd_trans (Int.natCast_dvd.mpr hp_norm) hndvd
          have hpdvd : (p : ℤ) ∣ f.coeff k :=
            (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpdvd_sq
          exact (Int.mul_ediv_cancel' hpdvd).symm
      exact hprim p hp hp_f
    rcases hβ_unit with ⟨bu, hbu⟩
    let e : GaussianInt := α * ((bu⁻¹ : GaussianIntˣ) : GaussianInt)
    have hα_norm : α.norm = 1 := by
      rw [hnorm_eq]
      exact (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) β).mpr ⟨bu, hbu⟩
    have he_norm : e.norm = 1 := by
      rw [show e = α * ((bu⁻¹ : GaussianIntˣ) : GaussianInt) from rfl, Zsqrtd.norm_mul,
        hα_norm, one_mul]
      exact (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) _).mpr bu⁻¹.isUnit
    refine ⟨e, he_norm, ?_⟩
    have hmul' := congrArg (fun p => C ((bu⁻¹ : GaussianIntˣ) : GaussianInt) * p) hrel
    simp only [← mul_assoc, ← map_mul] at hmul'
    have hbu_inv : ((bu⁻¹ : GaussianIntˣ) : GaussianInt) * β = 1 := by
      rw [← hbu, Units.inv_mul]
    rw [hbu_inv, map_one, one_mul] at hmul'
    rw [hmul', mul_comm ((bu⁻¹ : GaussianIntˣ) : GaussianInt) α]
  have hunit_cases : ∀ e : GaussianInt, e.norm = 1 →
      (e.re = 1 ∧ e.im = 0) ∨ (e.re = -1 ∧ e.im = 0) ∨
      (e.re = 0 ∧ e.im = 1) ∨ (e.re = 0 ∧ e.im = -1) := by
    intro e he
    simp only [Zsqrtd.norm_def] at he
    have hsq : e.re ^ 2 + e.im ^ 2 = 1 := by linarith
    have hr1 : -1 ≤ e.re := by nlinarith
    have hr2 : e.re ≤ 1 := by nlinarith
    have hi1 : -1 ≤ e.im := by nlinarith
    have hi2 : e.im ≤ 1 := by nlinarith
    interval_cases hr : e.re <;> interval_cases hi : e.im <;> omega
  have hmatch : ∀ e : GaussianInt, ∀ a b : Polynomial ℤ, e.norm = 1 →
      vG = C e * (a.map intToGi + C ⟨0, 1⟩ * b.map intToGi) →
      ((t₁ = a ∨ t₁ = -a) ∧ (t₂ = b ∨ t₂ = -b)) ∨
      ((t₁ = b ∨ t₁ = -b) ∧ (t₂ = a ∨ t₂ = -a)) := by
    intro e a b he hveq
    have h1 : ∀ n, t₁.coeff n = e.re * a.coeff n - e.im * b.coeff n := by
      intro n
      have := congrArg (fun x => (x.coeff n).re) hveq
      simp only [vG, coeff_add, coeff_C_mul, coeff_map, intToGi,
        Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_add, Zsqrtd.im_mul] at this
      change t₁.coeff n + (0 * t₂.coeff n + -1 * 1 * 0) =
        e.re * (a.coeff n + (0 * b.coeff n + -1 * 1 * 0)) +
        -1 * e.im * (0 + (0 * 0 + 1 * b.coeff n)) at this
      linarith
    have h2 : ∀ n, t₂.coeff n = e.re * b.coeff n + e.im * a.coeff n := by
      intro n
      have := congrArg (fun x => (x.coeff n).im) hveq
      simp only [vG, coeff_add, coeff_C_mul, coeff_map, intToGi,
        Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_add, Zsqrtd.im_mul] at this
      change 0 + (0 * 0 + 1 * t₂.coeff n) = e.re * (0 + (0 * 0 + 1 * b.coeff n)) +
        e.im * (a.coeff n + (0 * b.coeff n + -1 * 1 * 0)) at this
      linarith
    rcases hunit_cases e he with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · left; refine ⟨Or.inl ?_, Or.inl ?_⟩
      · ext n; simp [h1 n, hr, hi]
      · ext n; simp [h2 n, hr, hi]
    · left; refine ⟨Or.inr ?_, Or.inr ?_⟩
      · ext n; simp [h1 n, hr, hi]
      · ext n; simp [h2 n, hr, hi]
    · right; refine ⟨Or.inr ?_, Or.inl ?_⟩
      · ext n; simp [h1 n, hr, hi]
      · ext n; simp [h2 n, hr, hi]
    · right; refine ⟨Or.inl ?_, Or.inr ?_⟩
      · ext n; simp [h1 n, hr, hi]
      · ext n; simp [h2 n, hr, hi]
  have hvdvd : v ∣ u * uc := by rw [hu_prod, ← hv_prod]; exact dvd_mul_right _ _
  rcases hv_prime.dvd_or_dvd hvdvd with hvu | hvuc
  · rcases h_case uG uGc hfg_u hstar_u hu_irr hvu with ⟨e, he, hveq⟩
    exact hmatch e s₁ s₂ he hveq
  · rcases h_case uGc uG (by rw [mul_comm, hfg_u]) hstar_uc huc_irr hvuc with ⟨e, he, hveq⟩
    have hveq' : vG = C e * (s₁.map intToGi + C ⟨0, 1⟩ * (-s₂).map intToGi) := by
      simpa [uGc, Polynomial.map_neg, sub_eq_add_neg] using hveq
    rcases hmatch e s₁ (-s₂) he hveq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, by rcases h2 with h2 | h2 <;> [exact Or.inr h2; exact Or.inl (by simpa using h2)]⟩
    · right; exact ⟨by rcases h1 with h1 | h1 <;> [exact Or.inr h1; exact Or.inl (by simpa using h1)], h2⟩

private lemma euler_nat (n a b c d : ℕ)
    (h1 : n = a ^ 2 + b ^ 2) (h2 : n = c ^ 2 + d ^ 2)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (hne1 : ¬ (a = c ∧ b = d)) (hne2 : ¬ (a = d ∧ b = c)) :
    1 < Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n ∧
    Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n < n ∧
    1 < Nat.gcd (a * d + b * c) n ∧
    Nat.gcd (a * d + b * c) n < n := by
  have hd1_pos : 0 < Int.natAbs ((a : ℤ) * d - b * c) := by
    by_contra h0
    have heq : a * d = b * c := by
      have : (a : ℤ) * d - b * c = 0 := by omega
      exact_mod_cast sub_eq_zero.mp this
    have hac : a ∣ c := hab.dvd_of_dvd_mul_right (by rw [mul_comm c b, ← heq]; exact dvd_mul_right a d)
    have hca : c ∣ a := hcd.dvd_of_dvd_mul_right (show c ∣ a * d by rw [heq]; exact dvd_mul_left c b)
    have heq_ac : a = c := Nat.dvd_antisymm hac hca
    have heq_bd : b = d := by nlinarith
    exact hne1 ⟨heq_ac, heq_bd⟩
  have hd2_pos : 0 < a * d + b * c := by
    by_contra h0
    have had : a * d = 0 := by omega
    have hbc : b * c = 0 := by omega
    rcases mul_eq_zero.mp had with ha0 | hd0
    · subst ha0
      have hb1 : b = 1 := by simpa using hab
      have hc0 : c = 0 := by subst hb1; omega
      have hd1 : d = 1 := by subst hc0; simpa using hcd
      exact hne1 ⟨hc0.symm, hb1.trans hd1.symm⟩
    · subst hd0
      have hc1 : c = 1 := by simpa using hcd
      have hb0 : b = 0 := by subst hc1; omega
      have ha1 : a = 1 := by subst hb0; simpa using hab
      exact hne1 ⟨ha1.trans hc1.symm, hb0⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have : a = 0 ∧ b = 0 := by constructor <;> nlinarith
    simp [this.1, this.2] at hab
  have h1z : (n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast h1
  have h2z : (n : ℤ) = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by exact_mod_cast h2
  have hd1_lt : Int.natAbs ((a : ℤ) * d - b * c) < n := by
    have hlag : ((a : ℤ) * d - b * c) ^ 2 + ((a : ℤ) * c + b * d) ^ 2 = (n : ℤ) ^ 2 := by
      calc ((a : ℤ) * d - b * c) ^ 2 + ((a : ℤ) * c + b * d) ^ 2
          = ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by ring
        _ = (n : ℤ) * (n : ℤ) := by rw [← h1z, ← h2z]
        _ = (n : ℤ) ^ 2 := (sq (n : ℤ)).symm
    have hpos_other : 0 < (a : ℤ) * c + b * d := by
      by_contra hle
      have h0 : a * c + b * d = 0 := by omega
      have hac : a * c = 0 := by omega
      have hbd : b * d = 0 := by omega
      rcases mul_eq_zero.mp hac with ha0 | hc0
      · subst ha0
        have hb1 : b = 1 := by simpa using hab
        have hd0 : d = 0 := by subst hb1; omega
        have hc1 : c = 1 := by subst hd0; simpa using hcd
        exact hne2 ⟨hd0.symm, hb1.trans hc1.symm⟩
      · subst hc0
        have hd1 : d = 1 := by simpa using hcd
        have hb0 : b = 0 := by subst hd1; omega
        have ha1 : a = 1 := by subst hb0; simpa using hab
        exact hne2 ⟨ha1.trans hd1.symm, hb0⟩
    have hsq_lt : (Int.natAbs ((a : ℤ) * d - b * c) : ℤ) ^ 2 < (n : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; nlinarith
    exact_mod_cast (by nlinarith : (Int.natAbs ((a : ℤ) * d - b * c) : ℤ) < n)
  have hd2_lt : a * d + b * c < n := by
    have hlag : ((a * d + b * c : ℕ) : ℤ) ^ 2 + ((a : ℤ) * c - b * d) ^ 2 = (n : ℤ) ^ 2 := by
      calc ((a * d + b * c : ℕ) : ℤ) ^ 2 + ((a : ℤ) * c - b * d) ^ 2
          = ((a : ℤ) * d + b * c) ^ 2 + ((a : ℤ) * c - b * d) ^ 2 := by push_cast; ring
        _ = ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by ring
        _ = (n : ℤ) * (n : ℤ) := by rw [← h1z, ← h2z]
        _ = (n : ℤ) ^ 2 := (sq (n : ℤ)).symm
    have hne_ac : (a : ℤ) * c - b * d ≠ 0 := by
      intro h0
      have heq : a * c = b * d := by exact_mod_cast sub_eq_zero.mp h0
      have had : a ∣ d := hab.dvd_of_dvd_mul_right (by rw [mul_comm d b, ← heq]; exact dvd_mul_right a c)
      have hda : d ∣ a := hcd.symm.dvd_of_dvd_mul_right (show d ∣ a * c by rw [heq]; exact dvd_mul_left d b)
      have heq_ad : a = d := Nat.dvd_antisymm had hda
      have heq_bc : b = c := by nlinarith
      exact hne2 ⟨heq_ad, heq_bc⟩
    have hsq_lt : ((a * d + b * c : ℕ) : ℤ) ^ 2 < (n : ℤ) ^ 2 := by
      have : 0 < ((a : ℤ) * c - b * d) ^ 2 := sq_pos_of_ne_zero hne_ac
      nlinarith
    exact_mod_cast (by nlinarith : ((a * d + b * c : ℕ) : ℤ) < n)
  have hmul : n ∣ Int.natAbs ((a : ℤ) * d - b * c) * (a * d + b * c) := by
    have hz : (n : ℤ) ∣ ((a : ℤ) * d - b * c) * ((a : ℤ) * d + b * c) := by
      refine ⟨(a : ℤ) ^ 2 - (c : ℤ) ^ 2, ?_⟩
      have hb2 : (b : ℤ) ^ 2 = (n : ℤ) - (a : ℤ) ^ 2 := by linarith
      have hd2 : (d : ℤ) ^ 2 = (n : ℤ) - (c : ℤ) ^ 2 := by linarith
      calc ((a : ℤ) * d - b * c) * ((a : ℤ) * d + b * c)
          = (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - (b : ℤ) ^ 2 * (c : ℤ) ^ 2 := by ring
        _ = (a : ℤ) ^ 2 * ((n : ℤ) - (c : ℤ) ^ 2) - ((n : ℤ) - (a : ℤ) ^ 2) * (c : ℤ) ^ 2 := by
              rw [hb2, hd2]
        _ = (n : ℤ) * ((a : ℤ) ^ 2 - (c : ℤ) ^ 2) := by ring
    have hna := Int.natAbs_dvd_natAbs.mpr hz
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
    have heq_abs : Int.natAbs ((a : ℤ) * d + b * c) = a * d + b * c := by
      have : (a : ℤ) * d + b * c = ((a * d + b * c : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rwa [heq_abs] at hna
  have hgcd1_lt : Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n < n := by
    refine lt_of_le_of_ne (Nat.gcd_le_right _ hn_pos) ?_
    intro heq
    have hd : n ∣ Int.natAbs ((a : ℤ) * d - b * c) := by
      rw [← heq]; exact Nat.gcd_dvd_left _ _
    have := Nat.le_of_dvd hd1_pos hd; omega
  have hgcd2_lt : Nat.gcd (a * d + b * c) n < n := by
    refine lt_of_le_of_ne (Nat.gcd_le_right _ hn_pos) ?_
    intro heq
    have hd : n ∣ a * d + b * c := by
      rw [← heq]; exact Nat.gcd_dvd_left _ _
    have := Nat.le_of_dvd hd2_pos hd; omega
  have hgcd1_gt : 1 < Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n := by
    have hpos := Nat.gcd_pos_of_pos_right (Int.natAbs ((a : ℤ) * d - b * c)) hn_pos
    by_contra hle
    have hcop : Nat.Coprime n (Int.natAbs ((a : ℤ) * d - b * c)) := by
      unfold Nat.Coprime; rw [Nat.gcd_comm]; omega
    have := Nat.le_of_dvd hd2_pos (hcop.dvd_of_dvd_mul_left hmul); omega
  have hgcd2_gt : 1 < Nat.gcd (a * d + b * c) n := by
    have hpos := Nat.gcd_pos_of_pos_right (a * d + b * c) hn_pos
    by_contra hle
    have hcop : Nat.Coprime n (a * d + b * c) := by
      unfold Nat.Coprime; rw [Nat.gcd_comm]; omega
    have := Nat.le_of_dvd hd1_pos (hcop.dvd_of_dvd_mul_right hmul); omega
  exact ⟨hgcd1_gt, hgcd1_lt, hgcd2_gt, hgcd2_lt⟩

private lemma mo_example :
    let X : Polynomial ℚ := Polynomial.X
    let s₁ : Polynomial ℚ := X ^ 2 - 20 * X - 14
    let s₂ : Polynomial ℚ := 3 * X ^ 2 + 7 * X - 31
    let t₁ : Polynomial ℚ := -3 * X ^ 2 - 2 * X - 34
    let t₂ : Polynomial ℚ := -X ^ 2 + 5 * X - 1
    let f : Polynomial ℚ := 10 * X ^ 4 + 2 * X ^ 3 + 235 * X ^ 2 + 126 * X + 1157
    let g₁ : Polynomial ℚ := X ^ 2 + X + Polynomial.C (13 / 2 : ℚ)
    let g₂ : Polynomial ℚ := X ^ 2 - Polynomial.C (4 / 5 : ℚ) * X + Polynomial.C (89 / 5 : ℚ)
    f = s₁ ^ 2 + s₂ ^ 2 ∧ f = t₁ ^ 2 + t₂ ^ 2 ∧
    IsCoprime s₁ s₂ ∧ IsCoprime t₁ t₂ ∧ IsCoprime s₂ f ∧ IsCoprime t₂ f ∧
    ¬ f ∣ s₁ * t₂ - s₂ * t₁ ∧ ¬ f ∣ s₁ * t₂ + s₂ * t₁ ∧
    g₁.Monic ∧ g₂.Monic ∧ g₁.natDegree = 2 ∧ g₂.natDegree = 2 ∧
    (∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₁) ∧
    (∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₂) ∧
    f = 10 * g₁ * g₂ := by
  dsimp only
  set s₁ : Polynomial ℚ := X ^ 2 - 20 * X - 14
  set s₂ : Polynomial ℚ := 3 * X ^ 2 + 7 * X - 31
  set t₁ : Polynomial ℚ := -3 * X ^ 2 - 2 * X - 34
  set t₂ : Polynomial ℚ := -X ^ 2 + 5 * X - 1
  set f : Polynomial ℚ := 10 * X ^ 4 + 2 * X ^ 3 + 235 * X ^ 2 + 126 * X + 1157
  set g₁ : Polynomial ℚ := X ^ 2 + X + C (13 / 2 : ℚ)
  set g₂ : Polynomial ℚ := X ^ 2 - C (4 / 5 : ℚ) * X + C (89 / 5 : ℚ)
  have hs : f = s₁ ^ 2 + s₂ ^ 2 := by simp only [f, s₁, s₂]; ring
  have ht : f = t₁ ^ 2 + t₂ ^ 2 := by simp only [f, t₁, t₂]; ring
  have hcs : IsCoprime s₁ s₂ := by
    refine ⟨C (47985⁻¹ : ℚ) * (-436 - 201 * X), C (47985⁻¹ : ℚ) * (-1351 + 67 * X), ?_⟩
    have hpoly : (-436 - 201 * X) * s₁ + (-1351 + 67 * X) * s₂ = (47985 : Polynomial ℚ) := by
      simp only [s₁, s₂]; ring
    calc C (47985⁻¹ : ℚ) * (-436 - 201 * X) * s₁ + C (47985⁻¹ : ℚ) * (-1351 + 67 * X) * s₂
        = C (47985⁻¹ : ℚ) * ((-436 - 201 * X) * s₁ + (-1351 + 67 * X) * s₂) := by ring
      _ = C (47985⁻¹ : ℚ) * C (47985 : ℚ) := by rw [hpoly, ← map_ofNat C 47985]
      _ = 1 := by rw [← map_mul]; norm_num
  have hct : IsCoprime t₁ t₂ := by
    refine ⟨C (3885⁻¹ : ℚ) * (-116 + 17 * X), C (3885⁻¹ : ℚ) * (59 - 51 * X), ?_⟩
    have hpoly : (-116 + 17 * X) * t₁ + (59 - 51 * X) * t₂ = (3885 : Polynomial ℚ) := by
      simp only [t₁, t₂]; ring
    calc C (3885⁻¹ : ℚ) * (-116 + 17 * X) * t₁ + C (3885⁻¹ : ℚ) * (59 - 51 * X) * t₂
        = C (3885⁻¹ : ℚ) * ((-116 + 17 * X) * t₁ + (59 - 51 * X) * t₂) := by ring
      _ = C (3885⁻¹ : ℚ) * C (3885 : ℚ) := by rw [hpoly, ← map_ofNat C 3885]
      _ = 1 := by rw [← map_mul]; norm_num
  have hcs2f : IsCoprime s₂ f := by rw [hs, add_comm]; exact isCoprime_of_sum_sq hcs.symm
  have hct2f : IsCoprime t₂ f := by rw [ht, add_comm]; exact isCoprime_of_sum_sq hct.symm
  have hg1_mon : g₁.Monic := by
    have : g₁ = X ^ 2 + (X + C (13 / 2 : ℚ)) := by simp only [g₁]; ring
    rw [this]
    exact monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt degree_X_le (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num))))
  have hg2_mon : g₂.Monic := by
    have : g₂ = X ^ 2 + (-C (4 / 5 : ℚ) * X + C (89 / 5 : ℚ)) := by simp only [g₂]; ring
    rw [this]
    refine monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_))
    · rw [neg_mul, degree_neg]
      exact lt_of_le_of_lt (degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add degree_C_le degree_X_le) (by norm_num))
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hg1_deg : g₁.natDegree = 2 := by
    have : g₁ = X ^ 2 + (X + C (13 / 2 : ℚ)) := by simp only [g₁]; ring
    rw [this, natDegree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      exact lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt degree_X_le (by norm_num))
          (lt_of_le_of_lt degree_C_le (by norm_num)))
  have hg2_deg : g₂.natDegree = 2 := by
    have : g₂ = X ^ 2 + (-C (4 / 5 : ℚ) * X + C (89 / 5 : ℚ)) := by simp only [g₂]; ring
    rw [this, natDegree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [neg_mul, degree_neg]
        exact lt_of_le_of_lt (degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add degree_C_le degree_X_le) (by norm_num))
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have h2g1 : (2 : Polynomial ℚ) * g₁ = 2 * X ^ 2 + 2 * X + 13 := by
    calc (2 : Polynomial ℚ) * g₁
        = C (2 : ℚ) * (X ^ 2 + X + C (13 / 2 : ℚ)) := by simp only [g₁, map_ofNat]
      _ = C (2 : ℚ) * X ^ 2 + C (2 : ℚ) * X + C (2 : ℚ) * C (13 / 2 : ℚ) := by ring
      _ = C (2 : ℚ) * X ^ 2 + C (2 : ℚ) * X + C (13 : ℚ) := by rw [← map_mul]; norm_num
      _ = 2 * X ^ 2 + 2 * X + 13 := by simp only [map_ofNat]
  have h5g2 : (5 : Polynomial ℚ) * g₂ = 5 * X ^ 2 - 4 * X + 89 := by
    calc (5 : Polynomial ℚ) * g₂
        = C (5 : ℚ) * (X ^ 2 - C (4 / 5 : ℚ) * X + C (89 / 5 : ℚ)) := by simp only [g₂, map_ofNat]
      _ = C (5 : ℚ) * X ^ 2 - C (5 : ℚ) * C (4 / 5 : ℚ) * X + C (5 : ℚ) * C (89 / 5 : ℚ) := by ring
      _ = C (5 : ℚ) * X ^ 2 - C (4 : ℚ) * X + C (89 : ℚ) := by
            rw [← map_mul, ← map_mul]; norm_num
      _ = 5 * X ^ 2 - 4 * X + 89 := by simp only [map_ofNat]
  have hd1_g1 : g₁ ∣ s₁ * t₂ - s₂ * t₁ := by
    refine ⟨(-80 + 22 * X + 4 * X ^ 2) * 2, ?_⟩
    calc s₁ * t₂ - s₂ * t₁ = (2 * X ^ 2 + 2 * X + 13) * (-80 + 22 * X + 4 * X ^ 2) := by
          simp only [s₁, s₂, t₁, t₂]; ring
      _ = g₁ * ((-80 + 22 * X + 4 * X ^ 2) * 2) := by rw [← h2g1]; ring
  have hf_g1 : g₁ ∣ f := by
    refine ⟨(89 - 4 * X + 5 * X ^ 2) * 2, ?_⟩
    calc f = (2 * X ^ 2 + 2 * X + 13) * (89 - 4 * X + 5 * X ^ 2) := by simp only [f]; ring
      _ = g₁ * ((89 - 4 * X + 5 * X ^ 2) * 2) := by rw [← h2g1]; ring
  have hd2_g2 : g₂ ∣ s₁ * t₂ + s₂ * t₁ := by
    refine ⟨(12 - 2 * X - 2 * X ^ 2) * 5, ?_⟩
    calc s₁ * t₂ + s₂ * t₁ = (5 * X ^ 2 - 4 * X + 89) * (12 - 2 * X - 2 * X ^ 2) := by
          simp only [s₁, s₂, t₁, t₂]; ring
      _ = g₂ * ((12 - 2 * X - 2 * X ^ 2) * 5) := by rw [← h5g2]; ring
  have hf_g2 : g₂ ∣ f := by
    refine ⟨(13 + 2 * X + 2 * X ^ 2) * 5, ?_⟩
    calc f = (5 * X ^ 2 - 4 * X + 89) * (13 + 2 * X + 2 * X ^ 2) := by simp only [f]; ring
      _ = g₂ * ((13 + 2 * X + 2 * X ^ 2) * 5) := by rw [← h5g2]; ring
  have hbez2 : C (125⁻¹ : ℚ) * ((s₁ * t₂ + s₂ * t₁) + f) = g₂ := by
    have hpoly : (s₁ * t₂ + s₂ * t₁) + f = 25 * (5 * X ^ 2 - 4 * X + 89) := by
      simp only [s₁, s₂, t₁, t₂, f]; ring
    calc C (125⁻¹ : ℚ) * ((s₁ * t₂ + s₂ * t₁) + f)
        = C (125⁻¹ : ℚ) * (C (25 : ℚ) * (C (5 : ℚ) * g₂)) := by
            rw [hpoly, ← h5g2, map_ofNat, map_ofNat]
      _ = (C (125⁻¹ : ℚ) * C (25 : ℚ) * C (5 : ℚ)) * g₂ := by ring
      _ = g₂ := by rw [← map_mul, ← map_mul]; norm_num
  have hdiv1 : ∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₁ := by
    intro h; constructor
    · rintro ⟨h1, h2⟩
      have hbez1' : C (12348⁻¹ : ℚ) * ((-26 - 5 * X) * (s₁ * t₂ - s₂ * t₁) + (46 + 4 * X) * f) = g₁ := by
        have hpoly : (-26 - 5 * X) * (s₁ * t₂ - s₂ * t₁) + (46 + 4 * X) * f =
            6174 * (2 * X ^ 2 + 2 * X + 13) := by
          simp only [s₁, s₂, t₁, t₂, f]; ring
        calc C (12348⁻¹ : ℚ) * ((-26 - 5 * X) * (s₁ * t₂ - s₂ * t₁) + (46 + 4 * X) * f)
            = C (12348⁻¹ : ℚ) * (C (6174 : ℚ) * (C (2 : ℚ) * g₁)) := by
                rw [hpoly, ← h2g1, map_ofNat, map_ofNat]
          _ = (C (12348⁻¹ : ℚ) * C (6174 : ℚ) * C (2 : ℚ)) * g₁ := by ring
          _ = g₁ := by rw [← map_mul, ← map_mul]; norm_num
      rw [← hbez1']
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)) _
    · intro hg; exact ⟨dvd_trans hg hd1_g1, dvd_trans hg hf_g1⟩
  have hdiv2 : ∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₂ := by
    intro h; constructor
    · rintro ⟨h1, h2⟩; rw [← hbez2]
      exact dvd_mul_of_dvd_right (dvd_add h1 h2) _
    · intro hg; exact ⟨dvd_trans hg hd2_g2, dvd_trans hg hf_g2⟩
  have hfac : f = 10 * g₁ * g₂ := by
    calc f = (2 * X ^ 2 + 2 * X + 13) * (5 * X ^ 2 - 4 * X + 89) := by simp only [f]; ring
      _ = (2 * g₁) * (5 * g₂) := by rw [h2g1, h5g2]
      _ = 10 * g₁ * g₂ := by ring
  have hf_deg : f.natDegree = 4 := by
    have h10 : (10 : Polynomial ℚ) = C (10 : ℚ) := (map_ofNat C 10).symm
    rw [hfac, mul_assoc, h10, natDegree_C_mul (by norm_num : (10 : ℚ) ≠ 0),
      natDegree_mul hg1_mon.ne_zero hg2_mon.ne_zero, hg1_deg, hg2_deg]
  have hndvd1 : ¬ f ∣ s₁ * t₂ - s₂ * t₁ := by
    intro hd
    have hfg : f ∣ g₁ := (hdiv1 f).mp ⟨hd, dvd_refl f⟩
    have := natDegree_le_of_dvd hfg hg1_mon.ne_zero; omega
  have hndvd2 : ¬ f ∣ s₁ * t₂ + s₂ * t₁ := by
    intro hd
    have hfg : f ∣ g₂ := (hdiv2 f).mp ⟨hd, dvd_refl f⟩
    have := natDegree_le_of_dvd hfg hg2_mon.ne_zero; omega
  exact ⟨hs, ht, hcs, hct, hcs2f, hct2f, hndvd1, hndvd2,
    hg1_mon, hg2_mon, hg1_deg, hg2_deg, hdiv1, hdiv2, hfac⟩

end Mo195893C2

theorem OMA.solution : type_of% @OMA.S_mo_195893_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d; constructor <;> ring
  · exact Mo195893C2.euler_poly_field
  · intro K _ f s₁ s₂ t₁ t₂ hfi hs ht
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hfi).dvd_or_dvd
      (Mo195893C2.dvd_mul_cross hs ht)
  · exact Mo195893C2.mod_sqrt_bridge
  · exact Mo195893C2.bf_poly_field
  · exact Mo195893C2.unique_int_poly
  · exact Mo195893C2.euler_nat
  · exact Mo195893C2.mo_example
