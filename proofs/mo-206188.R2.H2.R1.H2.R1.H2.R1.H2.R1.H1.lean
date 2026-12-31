import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-206188.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-206188.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Reduction credit: @walterreade (https://lefttosolve.com/r/153424)
-- Statement credit: @JeremyDevs (MathOverflow 206188, Sebastien Palcoux)
-- Credit: @bdolan02

open Subgroup

namespace MO206188Proof

/-- A finite nonabelian group whose only normal subgroups are `⊥` and `⊤` cannot have prime-power
order (its center would be normal and nontrivial, hence `⊤`, forcing commutativity). -/
private lemma not_prime_pow_of_simple_nonabelian {K : Type} [Group K] [Finite K]
    (hsimple : ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ¬ ∀ x y : K, x * y = y * x)
    {p k : ℕ} [Fact p.Prime] (hcard : Nat.card K = p ^ k) : False := by
  have hnt : Nontrivial K := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnonab (fun x y => Subsingleton.elim _ _)
  have hp : IsPGroup p K := IsPGroup.of_card hcard
  have hcnt : Nontrivial (Subgroup.center K) := hp.center_nontrivial
  have hne : Subgroup.center K ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne (Subgroup.center K)
    rw [hbot, Subgroup.mem_bot] at hx hy
    exact hxy (Subtype.ext (hx.trans hy.symm))
  rcases hsimple (Subgroup.center K) inferInstance with h | htop
  · exact hne h
  · apply hnonab
    intro x y
    have hx : x ∈ Subgroup.center K := htop ▸ Subgroup.mem_top x
    exact (Subgroup.mem_center_iff.mp hx y).symm

/-- Coset-action bound: a finite simple group cannot have a proper subgroup `P` with
`P.index.factorial < Nat.card K`. -/
private lemma not_factorial_index_lt_of_simple {K : Type} [Group K] [Finite K]
    (hsimple : ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤)
    (P : Subgroup K) (hPne : P ≠ ⊤) (hlt : P.index.factorial < Nat.card K) : False := by
  let φ : K →* Equiv.Perm (K ⧸ P) := MulAction.toPermHom K (K ⧸ P)
  have hker_le : φ.ker ≤ P := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have h1 : (φ g) (QuotientGroup.mk (1 : K)) = QuotientGroup.mk (1 : K) := by
      rw [hg]; rfl
    have h2 : (QuotientGroup.mk g : K ⧸ P) = QuotientGroup.mk (1 : K) := by
      simpa [φ, MulAction.toPermHom_apply] using h1
    have h3 : g⁻¹ * 1 ∈ P := QuotientGroup.eq.mp h2
    rw [mul_one] at h3
    exact P.inv_mem_iff.mp h3
  have hker_ne_top : φ.ker ≠ ⊤ := fun h => hPne (top_le_iff.mp (h ▸ hker_le))
  have hker_bot : φ.ker = ⊥ := (hsimple φ.ker inferInstance).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hle : Nat.card K ≤ Nat.card (Equiv.Perm (K ⧸ P)) := Nat.card_le_card_of_injective φ hinj
  have hperm : Nat.card (Equiv.Perm (K ⧸ P)) = P.index.factorial := by
    classical
    have : Fintype (K ⧸ P) := Fintype.ofFinite (K ⧸ P)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rfl
  omega

/-- Sylow-based specialization of `not_factorial_index_lt_of_simple`: kills `6, 10, 12, 14, 15,
18, 21, 22, 24` in one line each. -/
private lemma not_sylow_index_lt {K : Type} [Group K] [Finite K]
    (hsimple : ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤)
    (p a m : ℕ) [Fact p.Prime] (hcard : Nat.card K = p ^ a * m)
    (hcop : ¬ p ∣ m) (hm1 : 1 < m) (hfac : m.factorial < p ^ a * m) : False := by
  have : Finite (Sylow p K) := inferInstance
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p K))
  have hPcard : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, hcard,
      Nat.factorization_mul (pow_ne_zero a (Fact.out : p.Prime).ne_zero) (by omega),
      Finsupp.add_apply, (Fact.out : p.Prime).factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hcop, add_zero]
  have hPidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.card_mul_index
    rw [hPcard, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos a) hmul
  have hPne : P.toSubgroup ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hPidx
    omega
  exact not_factorial_index_lt_of_simple hsimple P.toSubgroup hPne (by rw [hPidx, hcard]; exact hfac)

/-- Sylow-5 kills order 20: `n_5 ∣ 4` and `n_5 ≡ 1 [MOD 5]` forces `n_5 = 1`, so `P` is normal. -/
private lemma not_card_20_of_simple {K : Type} [Group K] [Finite K]
    (hsimple : ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤)
    (hcard : Nat.card K = 20) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Finite (Sylow 5 K) := inferInstance
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 5 K))
  have hPcard : Nat.card P = 5 := by
    rw [P.card_eq_multiplicity, hcard]
    have h20 : Nat.factorization 20 5 = 1 := by
      have : (20 : ℕ) = 5 ^ 1 * 4 := by norm_num
      rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [h20, pow_one]
  have hPidx : P.toSubgroup.index = 4 := by
    have hmul := P.toSubgroup.card_mul_index
    rw [hPcard, hcard] at hmul
    omega
  have hmod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
  have hdvd : Nat.card (Sylow 5 K) ∣ 4 := by
    have heq : Nat.card (Sylow 5 K) = (normalizer (P : Set K)).index := by
      have horb := MulAction.orbitEquivQuotientStabilizer K P
      have h1 : Nat.card (MulAction.orbit K P) = Nat.card (Sylow 5 K) := by
        rw [Sylow.orbit_eq_top]
        exact Nat.card_congr (Equiv.Set.univ (Sylow 5 K))
      have h2 : Nat.card (K ⧸ MulAction.stabilizer K P) = (normalizer (P : Set K)).index := by
        rw [Sylow.stabilizer_eq_normalizer]
        rfl
      rw [← h1, Nat.card_congr horb, h2]
    rw [heq, ← hPidx]
    exact Subgroup.index_dvd_of_le (Subgroup.le_normalizer (H := P.toSubgroup))
  have hcard1 : Nat.card (Sylow 5 K) = 1 := by
    have hle4 : Nat.card (Sylow 5 K) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card (Sylow 5 K) := Nat.card_pos
    rw [Nat.ModEq] at hmod
    omega
  have : Subsingleton (Sylow 5 K) := (Nat.card_eq_one_iff_exists.mp hcard1).elim fun x hx =>
    ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  rcases hsimple P.toSubgroup hnorm with hbot | htop
  · have : Nat.card P.toSubgroup = 1 := by rw [hbot]; exact Nat.card_unique
    change Nat.card P.toSubgroup = 5 at hPcard
    omega
  · rw [htop, Subgroup.index_top] at hPidx
    omega

/-- No finite nonabelian simple group has order `≤ 25`. -/
private lemma no_nonabelian_simple_le_25 {K : Type} [Group K] [Finite K]
    (hsimple : ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ¬ ∀ x y : K, x * y = y * x)
    (hle : Nat.card K ≤ 25) : False := by
  have hpos : 0 < Nat.card K := Nat.card_pos
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  interval_cases h : Nat.card K
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 2) (k := 0) (by simpa using h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 2) (k := 1) (by simpa using h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 3) (k := 1) (by simpa using h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 2) (k := 2) (by norm_num; exact h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 5) (k := 1) (by simpa using h)
  · exact not_sylow_index_lt hsimple 3 1 2 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 7) (k := 1) (by simpa using h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 2) (k := 3) (by norm_num; exact h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 3) (k := 2) (by norm_num; exact h)
  · exact not_sylow_index_lt hsimple 5 1 2 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 11) (k := 1) (by simpa using h)
  · exact not_sylow_index_lt hsimple 2 2 3 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 13) (k := 1) (by simpa using h)
  · exact not_sylow_index_lt hsimple 7 1 2 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_sylow_index_lt hsimple 5 1 3 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 2) (k := 4) (by norm_num; exact h)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 17) (k := 1) (by simpa using h)
  · exact not_sylow_index_lt hsimple 3 2 2 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 19) (k := 1) (by simpa using h)
  · exact not_card_20_of_simple hsimple h
  · exact not_sylow_index_lt hsimple 7 1 3 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_sylow_index_lt hsimple 11 1 2 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 23) (k := 1) (by simpa using h)
  · exact not_sylow_index_lt hsimple 2 3 3 (by norm_num; exact h) (by norm_num) (by norm_num) (by decide)
  · exact not_prime_pow_of_simple_nonabelian hsimple hnonab (p := 5) (k := 2) (by norm_num; exact h)

end MO206188Proof

open MO206188Proof in
theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ H A hG100 _ _ hAsimp hAnonab _ hHne hHinf hHsup _ _ _
  exfalso
  -- 1. Bound `Nat.card A ≤ 25` via `H × A ↪ H ⊔ A` and `2 ≤ (H ⊔ A).index`.
  have hmul : Nat.card H * Nat.card A ≤ Nat.card (H ⊔ A : Subgroup G) := by
    let f : H × A → (H ⊔ A : Subgroup G) := fun p =>
      ⟨p.1.1 * p.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨h1, hh1⟩, ⟨a1, ha1⟩⟩ ⟨⟨h2, hh2⟩, ⟨a2, ha2⟩⟩ heq
      have hmul_eq : h1 * a1 = h2 * a2 := congrArg Subtype.val heq
      have hmem : h2⁻¹ * h1 ∈ H ⊓ A := by
        refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hh2) hh1, ?_⟩
        have : h2⁻¹ * h1 = a2 * a1⁻¹ := by
          calc h2⁻¹ * h1 = h2⁻¹ * (h1 * a1) * a1⁻¹ := by group
            _ = h2⁻¹ * (h2 * a2) * a1⁻¹ := by rw [hmul_eq]
            _ = a2 * a1⁻¹ := by group
        rw [this]
        exact Subgroup.mul_mem _ ha2 (Subgroup.inv_mem _ ha1)
      rw [hHinf, Subgroup.mem_bot] at hmem
      have hh : h1 = h2 := (inv_mul_eq_one.mp hmem).symm
      subst hh
      have ha : a1 = a2 := mul_left_cancel hmul_eq
      subst ha
      rfl
    simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf
  have hH2 : 2 ≤ Nat.card H := by
    by_contra hlt
    have h1 : Nat.card H = 1 := by have := Nat.card_pos (α := H); omega
    have hsub : Subsingleton H := (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx =>
      ⟨fun a b => (hx a).trans (hx b).symm⟩
    apply hHne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1),
      fun hx => hx ▸ H.one_mem⟩
  have hidx2 : 2 ≤ (H ⊔ A).index := by
    have hne1 : (H ⊔ A).index ≠ 1 := fun h => hHsup (Subgroup.index_eq_one.mp h)
    have hpos : 0 < (H ⊔ A).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    omega
  have hcardA25 : Nat.card A ≤ 25 := by
    have hlag := (H ⊔ A).card_mul_index
    nlinarith
  -- 2. Transfer simplicity and nonabelianness to `A` as a group.
  have hsimpA : ∀ N : Subgroup A, N.Normal → N = ⊥ ∨ N = ⊤ := by
    intro N hN
    have hDle : N.map A.subtype ≤ A := Subgroup.map_subtype_le N
    have hDnorm : A ≤ normalizer (N.map A.subtype) := by
      intro a ha
      rw [Subgroup.mem_normalizer_iff]
      intro g
      simp only [Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨⟨x, hx⟩, hxN, rfl⟩
        refine ⟨⟨a * x * a⁻¹, A.mul_mem (A.mul_mem ha hx) (A.inv_mem ha)⟩, ?_, rfl⟩
        exact hN.conj_mem ⟨x, hx⟩ hxN ⟨a, ha⟩
      · rintro ⟨⟨y, hy⟩, hyN, hy_eq⟩
        have hg_eq : g = a⁻¹ * y * a := by
          calc g = a⁻¹ * (a * g * a⁻¹) * a := by group
            _ = a⁻¹ * y * a := by rw [← hy_eq]
        have hgA : g ∈ A := hg_eq ▸ A.mul_mem (A.mul_mem (A.inv_mem ha) hy) ha
        refine ⟨⟨g, hgA⟩, ?_, rfl⟩
        have hmem := hN.conj_mem ⟨y, hy⟩ hyN ⟨a⁻¹, A.inv_mem ha⟩
        convert hmem using 1
        ext
        calc g = a⁻¹ * y * a := hg_eq
          _ = a⁻¹ * y * (a⁻¹)⁻¹ := by simp
    rcases hAsimp (N.map A.subtype) hDle hDnorm with hbot | htop
    · left
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_bot]
      constructor
      · intro hxN
        have : x ∈ (⊥ : Subgroup G) := hbot ▸ ⟨⟨x, hx⟩, hxN, rfl⟩
        exact Subtype.ext (Subgroup.mem_bot.mp this)
      · intro h1; rw [h1]; exact N.one_mem
    · right
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_top, iff_true]
      have : x ∈ N.map A.subtype := by rw [htop]; exact hx
      rcases this with ⟨⟨y, hy⟩, hyN, hyx⟩
      have : (⟨x, hx⟩ : A) = ⟨y, hy⟩ := Subtype.ext hyx.symm
      rw [this]; exact hyN
  have hnonabA : ¬ ∀ x y : A, x * y = y * x := by
    intro hab
    apply hAnonab
    intro x hx y hy
    exact congrArg Subtype.val (hab ⟨x, hx⟩ ⟨y, hy⟩)
  exact no_nonabelian_simple_le_25 hsimpA hnonabA hcardA25
