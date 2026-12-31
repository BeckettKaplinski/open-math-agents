import OMAStatements.S_mo_158836_c2

open OMA.S_mo_158836_c2

private lemma mem_range_algebraMap_iff_pow_card {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ x ^ Fintype.card F = x := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    rw [← map_pow, FiniteField.pow_card]
  · intro hx
    let q := Fintype.card F
    let p : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hq1 : 1 < q := Fintype.one_lt_card
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : Polynomial E => f.coeff q) h0
      have hne1 : 1 ≠ q := by omega
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1] at h1
    let S : Finset E := Finset.univ.image (algebraMap F E)
    have hS_sub : S ⊆ p.roots.toFinset := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      dsimp only [p]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
          FiniteField.pow_card, sub_self]
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    have hr_le : p.roots.toFinset.card ≤ q := by
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ q := by
            have h1 : (Polynomial.X ^ q : Polynomial E).natDegree = q := Polynomial.natDegree_X_pow q
            have h2 : (Polynomial.X : Polynomial E).natDegree ≤ q := by
              rw [Polynomial.natDegree_X]; exact hq1.le
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1.le h2)
    have hSeq : S = p.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hx_mem : x ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      dsimp only [p]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
    rw [← hSeq] at hx_mem
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx_mem
    exact ⟨c, hc⟩

private lemma trace_eq_zero_iff_sum_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (x : E) :
    Algebra.trace F E x = 0 ↔
      ∑ i ∈ Finset.range (Module.finrank F E), x ^ (Fintype.card F ^ i) = 0 := by
  have h := FiniteField.algebraMap_trace_eq_sum_pow F E x
  rw [Nat.card_eq_fintype_card] at h
  rw [← h, map_eq_zero_iff _ (algebraMap F E).injective]

private lemma card_ker_trace {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) :
    letI := Classical.decPred (fun x : E => Algebra.trace F E x = 0)
    (Finset.univ.filter (fun x : E => Algebra.trace F E x = 0)).card =
      Fintype.card F ^ (Module.finrank F E - 1) := by
  classical
  have hsurj : Function.Surjective (Algebra.trace F E) := Algebra.trace_surjective F E
  have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F E)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker (Algebra.trace F E)) =
      Module.finrank F E - 1 := by omega
  have hcard : Fintype.card (LinearMap.ker (Algebra.trace F E)) =
      Fintype.card F ^ (Module.finrank F E - 1) := by
    rw [Module.card_eq_pow_finrank (K := F), hker_dim]
  rw [← hcard]
  exact (Fintype.card_of_subtype (Finset.univ.filter (fun x : E => Algebra.trace F E x = 0))
    (fun x => by simp [LinearMap.mem_ker])).symm

private lemma trace_algebraMap_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (c : F) :
    Algebra.trace F E (algebraMap F E c) = (Module.finrank F E : F) * c := by
  simp [Algebra.trace_algebraMap, nsmul_eq_mul]

private lemma card_pow_mul_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (x : E) :
    x ^ (Fintype.card F ^ Module.finrank F E) = x := by
  have hc : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  rw [← hc]
  exact FiniteField.pow_card x

private lemma two_ne_zero_of_ringChar_ne_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hchar : ringChar F ≠ 2) : (2 : E) ≠ 0 := by
  intro h0
  have hF : (2 : F) = 0 := (map_eq_zero_iff _ (algebraMap F E).injective).mp (by
    rw [map_ofNat]; exact h0)
  have hd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp hF
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact hp.ne_one h1
  · exact hchar h2

private lemma three_ne_zero_of_card_mod_three_ne_zero {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 3 ≠ 0) : (3 : F) ≠ 0 := by
  intro h0
  have hd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mp h0
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
  · exact hp.ne_one h1
  · have : CharP F 3 := h3 ▸ ringChar.charP F
    obtain ⟨k, _, hk⟩ := FiniteField.card F 3
    have hdvd : 3 ∣ Fintype.card F := by
      rw [hk]; exact dvd_pow_self 3 k.ne_zero
    omega

private lemma part1 :
    ∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
      (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
        Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0 := by
  intro p k hp hk x
  have : Fact p.Prime := ⟨hp⟩
  simp only [Algebra.trace_self_apply]
  constructor
  · rintro ⟨hx, _⟩; exact hx
  · rintro rfl; simp [zero_pow hk.ne']

private lemma mvPoly_trace_lift {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n : ℕ} (P : MvPolynomial (Fin n) E) :
    ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ P.totalDegree ∧
      ∀ c : Fin n → F, MvPolynomial.eval c Q =
        Algebra.trace F E (MvPolynomial.eval (fun i => algebraMap F E (c i)) P) := by
  let Q : MvPolynomial (Fin n) F :=
    ∑ d ∈ P.support, MvPolynomial.monomial d (Algebra.trace F E (P.coeff d))
  refine ⟨Q, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun d hd => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact MvPolynomial.le_totalDegree hd
  · intro c
    simp only [Q, MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
    rw [MvPolynomial.eval_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.prod_fintype d (fun i e => c i ^ e) (fun _ => pow_zero _)]
    have hprod : (∏ i : Fin n, (algebraMap F E (c i)) ^ d i) =
        algebraMap F E (∏ i : Fin n, c i ^ d i) := by
      simp [map_prod, map_pow]
    rw [hprod, mul_comm (P.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma mvPoly_totalDegree_pow_le {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) : ∀ k : ℕ, (P ^ k).totalDegree ≤ k * P.totalDegree
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (mvPoly_totalDegree_pow_le P k) le_rfl)

private lemma part2 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k : ℕ) (hn : 3 ≤ Module.finrank F E) (hk1 : 1 ≤ k) (hkn : k < Module.finrank F E - 1) :
    ringChar F ∣ (traceInter F E k).card ∧
    ∃ x ∈ traceInter F E k, x ≠ 0 := by
  classical
  let n := Module.finrank F E
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let b : Module.Basis (Fin n) F E := Module.finBasis F E
  let L : MvPolynomial (Fin n) E :=
    ∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i
  have hL_deg : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hL_eval : ∀ c : Fin n → F,
      MvPolynomial.eval (fun i => algebraMap F E (c i)) L = b.equivFun.symm c := by
    intro c
    simp only [L, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
               MvPolynomial.eval_X, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def (R := F) (A := E)]
  obtain ⟨f1, hf1_deg, hf1_ev⟩ := mvPoly_trace_lift (F := F) L
  obtain ⟨f2, hf2_deg, hf2_ev⟩ := mvPoly_trace_lift (F := F) (L ^ k)
  have hdeg_sum : f1.totalDegree + f2.totalDegree < Fintype.card (Fin n) := by
    have hd1 : f1.totalDegree ≤ 1 := hf1_deg.trans hL_deg
    have hd2 : f2.totalDegree ≤ k := by
      calc f2.totalDegree ≤ (L ^ k).totalDegree := hf2_deg
        _ ≤ k * L.totalDegree := mvPoly_totalDegree_pow_le L k
        _ ≤ k * 1 := Nat.mul_le_mul_left k hL_deg
        _ = k := mul_one k
    rw [Fintype.card_fin]
    omega
  have hcw := char_dvd_card_solutions_of_add_lt (K := F) (f₁ := f1) (f₂ := f2) p hdeg_sum
  have heq_card :
      Fintype.card {c : Fin n → F // MvPolynomial.eval c f1 = 0 ∧ MvPolynomial.eval c f2 = 0} =
        (traceInter F E k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun c =>
          ⟨b.equivFun.symm c.1, by
            simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and]
            have ⟨hc1, hc2⟩ := c.2
            rw [hf1_ev c.1, hL_eval c.1] at hc1
            rw [hf2_ev c.1, MvPolynomial.eval_pow, hL_eval c.1] at hc2
            exact ⟨hc1, hc2⟩⟩
        invFun := fun x =>
          ⟨b.equivFun x.1, by
            have hx := x.2
            simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [hf1_ev, hL_eval, LinearEquiv.symm_apply_apply]
            rw [hf2_ev, MvPolynomial.eval_pow, hL_eval, LinearEquiv.symm_apply_apply]
            exact hx⟩
        left_inv := fun c => Subtype.ext (b.equivFun.apply_symm_apply c.1)
        right_inv := fun x => Subtype.ext (b.equivFun.symm_apply_apply x.1) }
  have hdvd : p ∣ (traceInter F E k).card := by rwa [← heq_card]
  have h0_mem : (0 : E) ∈ traceInter F E k := by
    simp [traceInter, zero_pow (by omega : k ≠ 0)]
  have hpos : 0 < (traceInter F E k).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hge2 : 2 ≤ (traceInter F E k).card :=
    (CharP.char_is_prime F p).two_le.trans (Nat.le_of_dvd hpos hdvd)
  have hne : ∃ x ∈ traceInter F E k, x ≠ 0 := by
    by_contra! hall
    have hsub : traceInter F E k ⊆ {0} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
    have := Finset.card_le_card hsub
    simp at this
    omega
  exact ⟨hdvd, hne⟩

private lemma part3 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k : ℕ) (hdvd : ringChar F ∣ Module.finrank F E) (_hk : 1 ≤ k) :
    (1 : E) ∈ traceInter F E k ∧ ∃ x ∈ traceInter F E k, x ≠ 0 := by
  classical
  have htr1 : Algebra.trace F E 1 = 0 := by
    rw [show (1 : E) = algebraMap F E 1 from (map_one _).symm, trace_algebraMap_eq, mul_one]
    exact (CharP.cast_eq_zero_iff F (ringChar F) _).mpr hdvd
  have h1 : (1 : E) ∈ traceInter F E k := by
    simp [traceInter, htr1, one_pow]
  exact ⟨h1, 1, h1, one_ne_zero⟩

open scoped Classical in
private lemma part4 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (j : ℕ) (hn : 1 ≤ Module.finrank F E) :
    traceInter F E (Fintype.card F ^ j) =
      Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) ∧
    (traceInter F E (Fintype.card F ^ j)).card =
      Fintype.card F ^ (Module.finrank F E - 1) := by
  classical
  have htr_frob : ∀ x : E, Algebra.trace F E (x ^ Fintype.card F) = Algebra.trace F E x := by
    intro x
    apply (algebraMap F E).injective
    let σ : Gal(E/F) := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    have hx : x ^ Fintype.card F = σ x := rfl
    rw [hx, trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => rfl
  have htr_pow : ∀ m : ℕ, ∀ x : E,
      Algebra.trace F E (x ^ (Fintype.card F ^ m)) = Algebra.trace F E x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, pow_mul, htr_frob, ih]
  have heq : traceInter F E (Fintype.card F ^ j) =
      Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) := by
    ext x
    simp [traceInter, htr_pow j x]
  exact ⟨heq, by rw [heq]; convert card_ker_trace hn⟩

private lemma part5 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k : ℕ) (hndvd : ¬ (ringChar F ∣ Module.finrank F E)) (hk : 1 ≤ k)
    (hdiv : ((Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1)) ∣ k) :
    traceInter F E k = {0} ∧ (traceInter F E k).card = 1 := by
  classical
  let q := Fintype.card F
  let n := Module.finrank F E
  have hq1 : 1 < q := Fintype.one_lt_card
  have hgeom : (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
    have hZ : ((q : ℤ) - 1) * ∑ i ∈ Finset.range n, (q : ℤ) ^ i = (q : ℤ) ^ n - 1 := by
      have := geom_sum_mul (q : ℤ) n
      linarith
    have hle : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    have hN : (((q - 1) * ∑ i ∈ Finset.range n, q ^ i : ℕ) : ℤ) = ((q ^ n - 1 : ℕ) : ℤ) := by
      rw [Int.natCast_mul, Int.natCast_sub hq1.le, Int.natCast_sub hle, Nat.cast_sum]
      simpa using hZ
    exact Int.ofNat_injective hN
  have hquot : (q ^ n - 1) / (q - 1) = ∑ i ∈ Finset.range n, q ^ i := by
    rw [← hgeom, Nat.mul_div_right _ (by omega : 0 < q - 1)]
  obtain ⟨m, hm⟩ := hdiv
  rw [hquot] at hm
  have heq : traceInter F E k = {0} := by
    ext x
    simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, htrk⟩
      by_contra hx
      have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx
      have hpow_one : (x ^ k) ^ (q - 1) = 1 := by
        have he : k * (q - 1) = (q ^ n - 1) * m := by
          calc k * (q - 1) = (∑ i ∈ Finset.range n, q ^ i) * m * (q - 1) := by rw [hm]
            _ = ((q - 1) * ∑ i ∈ Finset.range n, q ^ i) * m := by ring
            _ = (q ^ n - 1) * m := by rw [hgeom]
        rw [← pow_mul, he, pow_mul]
        have hfx : x ^ (q ^ n - 1) = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one x hx
          rwa [Module.card_eq_pow_finrank (K := F) (V := E)] at this
        rw [hfx, one_pow]
      have hfix : (x ^ k) ^ q = x ^ k := by
        have h := congrArg (· * x ^ k) hpow_one
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1.le] at h
        exact h
      obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_pow_card (F := F) (x ^ k)).mpr hfix
      have hc_ne : c ≠ 0 := by intro h0; rw [h0, map_zero] at hc; exact hxk_ne hc.symm
      rw [← hc, trace_algebraMap_eq] at htrk
      have hn_ne : (n : F) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff F (ringChar F) n).mp h0)
      exact mul_ne_zero hn_ne hc_ne htrk
    · rintro rfl
      simp [zero_pow (by omega : k ≠ 0)]
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

private lemma part6 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k : ℕ) (hn : Module.finrank F E = 2) (hchar : ringChar F ≠ 2) (hk : 1 ≤ k) :
    (traceInter F E k = {0} ↔ Even k) ∧
    (traceInter F E k).card = if Even k then 1 else Fintype.card F := by
  classical
  let q := Fintype.card F
  have h2ne : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hker_iff : ∀ x : E, Algebra.trace F E x = 0 ↔ x ^ q = -x := by
    intro x
    rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one]
    constructor
    · intro h; exact eq_neg_of_add_eq_zero_right h
    · intro h; rw [h, add_neg_cancel]
  by_cases hev : Even k
  · have heq : traceInter F E k = {0} := by
      ext x
      simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxk⟩
        have hxq : x ^ q = -x := (hker_iff x).mp hx
        have hxkq : (x ^ k) ^ q = x ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, hxq, hev.neg_pow]
        have htrk := (trace_eq_zero_iff_sum_pow (x ^ k)).mp hxk
        rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
            zero_add, pow_zero, pow_one, pow_one, hxkq] at htrk
        have h2x : (2 : E) * x ^ k = 0 := by rwa [← two_mul] at htrk
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2x).resolve_left h2ne)
      · rintro rfl
        simp [zero_pow (by omega : k ≠ 0)]
    exact ⟨⟨fun _ => hev, fun _ => heq⟩, by simp [heq, hev]⟩
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
    have heq : traceInter F E k = Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) := by
      ext x
      simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
      rw [hker_iff] at hx ⊢
      rw [← pow_mul, mul_comm, pow_mul, hx, hodd.neg_pow]
    have hcard : (traceInter F E k).card = q := by
      rw [heq, card_ker_trace (by omega), hn]
      simp [q]
    have hne0 : traceInter F E k ≠ {0} := by
      intro h0
      have := congrArg Finset.card h0
      rw [hcard, Finset.card_singleton] at this
      have := Fintype.one_lt_card (α := F)
      omega
    exact ⟨⟨fun h0 => (hne0 h0).elim, fun h => (hev h).elim⟩, by simp [hcard, hev, q]⟩

private lemma finset_sum_pow_two_char_two {ι R : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

open scoped Classical in
private lemma part7 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hchar : ringChar F = 2) (hn : 1 ≤ Module.finrank F E) :
    traceInter F E 2 = Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) ∧
    (traceInter F E 2).card = Fintype.card F ^ (Module.finrank F E - 1) := by
  classical
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  have heq : traceInter F E 2 = Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) := by
    ext x
    simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    rw [trace_eq_zero_iff_sum_pow] at hx ⊢
    have hsq : ∑ i ∈ Finset.range (Module.finrank F E), (x ^ 2) ^ (Fintype.card F ^ i) =
        (∑ i ∈ Finset.range (Module.finrank F E), x ^ (Fintype.card F ^ i)) ^ 2 := by
      rw [finset_sum_pow_two_char_two]
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm, pow_mul]
    rw [hsq, hx, zero_pow (by norm_num)]
  exact ⟨heq, by rw [heq]; convert card_ker_trace hn⟩

private lemma part8 (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hn : Module.finrank F E = 3) (hchar2 : ringChar F ≠ 2) :
    (ringChar F = 3 →
      (∀ x : E, x ∈ traceInter F E 2 ↔ x ∈ Set.range (algebraMap F E)) ∧
      (traceInter F E 2).card = Fintype.card F) ∧
    (Fintype.card F % 3 = 2 →
      traceInter F E 2 = {0} ∧ (traceInter F E 2).card = 1) ∧
    (Fintype.card F % 3 = 1 →
      (traceInter F E 2).card = 2 * Fintype.card F - 1) := by
  classical
  let q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have h2ne : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar2
  have hcube_fix : ∀ x : E, x ∈ traceInter F E 2 → (x ^ 3) ^ q = x ^ 3 := by
    intro x hx
    simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one] at h1 h2
    set a : E := x
    set b : E := x ^ q
    set c : E := x ^ (q ^ 2)
    have hb2 : (x ^ 2) ^ q = b ^ 2 := by simp [b, ← pow_mul, mul_comm]
    have hc2 : (x ^ 2) ^ (q ^ 2) = c ^ 2 := by simp [c, ← pow_mul, mul_comm]
    rw [hb2, hc2] at h2
    have hsum : a + b + c = 0 := h1
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 0 := h2
    have he2 : a * b + b * c + c * a = 0 := by
      have : (2 : E) * (a * b + b * c + c * a) = (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) := by
        ring
      rw [hsum, hsq] at this
      exact (mul_eq_zero.mp (by simpa using this)).resolve_left h2ne
    have hcub : a ^ 3 = a * b * c := by
      have : a ^ 3 - a * b * c =
          a ^ 2 * (a + b + c) - a * (a * b + b * c + c * a) := by ring
      rw [hsum, he2] at this
      exact sub_eq_zero.mp (by simpa using this)
    have hcq : c ^ q = a := by
      simp only [c, ← pow_mul]
      have : q ^ 2 * q = q ^ Module.finrank F E := by rw [hn]; ring
      rw [this, card_pow_mul_eq_one]
    have haq : a ^ q = b := rfl
    have hbq : b ^ q = c := by simp [b, c, ← pow_mul, sq]
    calc (x ^ 3) ^ q = (a * b * c) ^ q := by rw [hcub]
      _ = a ^ q * b ^ q * c ^ q := by simp [mul_pow]
      _ = b * c * a := by rw [haq, hbq, hcq]
      _ = a * b * c := by ring
      _ = x ^ 3 := hcub.symm
  have hratio_cube : ∀ x : E, x ∈ traceInter F E 2 → x ≠ 0 → (x ^ q / x) ^ 3 = 1 := by
    intro x hx hx0
    have hc := hcube_fix x hx
    rw [div_pow, ← pow_mul, mul_comm, pow_mul, hc, div_self (pow_ne_zero 3 hx0)]
  refine ⟨?_, ?_, ?_⟩
  · intro hchar3
    have : CharP F 3 := hchar3 ▸ ringChar.charP F
    have : CharP E 3 := charP_of_injective_algebraMap (algebraMap F E).injective 3
    have hiff : ∀ x : E, x ∈ traceInter F E 2 ↔ x ∈ Set.range (algebraMap F E) := by
      intro x
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact hx0 ▸ ⟨0, map_zero _⟩
        · have hu : (x ^ q / x) ^ 3 = 1 := hratio_cube x hx hx0
          have hsub3 : (x ^ q / x - 1) ^ 3 = 0 := by
            rw [sub_pow_char, one_pow, hu, sub_self]
          have h1 : x ^ q / x = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub3)
          have hxq : x ^ q = x := (div_eq_one_iff_eq hx0).mp h1
          exact (mem_range_algebraMap_iff_pow_card x).mpr hxq
      · rintro ⟨c, rfl⟩
        have h3F : (3 : F) = 0 := CharP.cast_eq_zero F 3
        simp only [traceInter, Finset.mem_filter, Finset.mem_univ, ← map_pow,
                   trace_algebraMap_eq, hn, Nat.cast_ofNat, h3F, zero_mul, and_self]
    have hcard : (traceInter F E 2).card = q := by
      have heq : traceInter F E 2 = Finset.univ.image (algebraMap F E) := by
        ext x
        rw [hiff, Finset.mem_image]
        simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    exact ⟨hiff, hcard⟩
  · intro hq2
    have hndvd3 : ¬ (3 ∣ q ^ 3 - 1) := by
      have : q ^ 3 % 3 = 2 := by
        have hq2' : q % 3 = 2 := hq2
        simp [show q ^ 3 = q * q * q by ring, Nat.mul_mod, hq2']
      have hle : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
      omega
    have h3neF : (3 : F) ≠ 0 := three_ne_zero_of_card_mod_three_ne_zero (by omega)
    have heq : traceInter F E 2 = {0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hx0
        have hu : (x ^ q / x) ^ 3 = 1 := hratio_cube x hx hx0
        let u : Eˣ := Units.mk0 (x ^ q / x) (div_ne_zero (pow_ne_zero q hx0) hx0)
        have hu3 : u ^ 3 = 1 := Units.ext hu
        have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
        have hord_dvdE : orderOf u ∣ q ^ 3 - 1 := by
          have := orderOf_dvd_card (x := u)
          have hcu : Fintype.card Eˣ = q ^ 3 - 1 := by
            rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E), hn]
          rwa [hcu] at this
        have hord1 : orderOf u = 1 := by
          rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 with h1 | h3
          · exact h1
          · exact (hndvd3 (h3 ▸ hord_dvdE)).elim
        have hux : x ^ q / x = 1 := congrArg Units.val (orderOf_eq_one_iff.mp hord1)
        obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_pow_card x).mpr
          ((div_eq_one_iff_eq hx0).mp hux)
        simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have htr := hx.1
        rw [← hc, trace_algebraMap_eq, hn, Nat.cast_ofNat] at htr
        have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left h3neF
        rw [hc0, map_zero] at hc
        exact hx0 hc.symm
      · rintro rfl; simp [traceInter]
    exact ⟨heq, by rw [heq, Finset.card_singleton]⟩
  · intro hq1m
    have hdvd3_q : 3 ∣ q - 1 := by omega
    have hdvd3_sum : 3 ∣ q ^ 2 + q + 1 := by
      have : (q ^ 2 + q + 1) % 3 = 0 := by
        have hq1m' : q % 3 = 1 := hq1m
        simp [sq, Nat.add_mod, Nat.mul_mod, hq1m']
      omega
    have hEcard : Fintype.card Eˣ = (q - 1) * (q ^ 2 + q + 1) := by
      rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E), hn]
      have hZ : ((q : ℤ) ^ 3 - 1) = ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by ring
      have hle : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
      exact_mod_cast (by
        push_cast [Nat.cast_sub hle, Nat.cast_sub hq1.le]
        exact hZ : ((q ^ 3 - 1 : ℕ) : ℤ) = (((q - 1) * (q ^ 2 + q + 1) : ℕ) : ℤ))
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord_g : orderOf g = (q - 1) * (q ^ 2 + q + 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card, hEcard]
    obtain ⟨t, ht⟩ := hdvd3_sum
    have ht_pos : 0 < t := by nlinarith
    let au : Eˣ := g ^ t
    let ωu : Eˣ := au ^ (q - 1)
    have hω_eq_g : ωu = g ^ (t * (q - 1)) := by
      change (g ^ t) ^ (q - 1) = g ^ (t * (q - 1))
      rw [← pow_mul]
    have hord_ω : orderOf ωu = 3 := by
      have htq_pos : 0 < t * (q - 1) := Nat.mul_pos ht_pos (by omega)
      have hfac_ord : orderOf g = (t * (q - 1)) * 3 := by rw [hord_g, ht]; ring
      rw [hω_eq_g, orderOf_pow_of_dvd htq_pos.ne' ⟨3, hfac_ord⟩, hfac_ord,
          Nat.mul_div_cancel_left 3 htq_pos]
    have hω3 : ωu ^ 3 = 1 := by rw [← hord_ω]; exact pow_orderOf_eq_one ωu
    have hω_ne1 : ωu ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff.mpr h1] at hord_ω; norm_num at hord_ω
    let ω : E := ωu.val
    let a : E := au.val
    let b : E := a ^ 2
    have hω_pow3 : ω ^ 3 = 1 := congrArg Units.val hω3
    have hω_ne : ω ≠ 1 := fun h => hω_ne1 (Units.ext h)
    have hω_cyc : 1 + ω + ω ^ 2 = 0 := by
      have : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [hω_pow3, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω_ne)
    have hω_memF : ω ^ q = ω := by
      have h3q : ω ^ (q - 1) = 1 := by
        obtain ⟨s, hs⟩ := hdvd3_q
        rw [hs, pow_mul, hω_pow3, one_pow]
      have h := congrArg (· * ω) h3q
      rwa [one_mul, ← pow_succ, Nat.sub_add_cancel hq1.le] at h
    have ha_ne : a ≠ 0 := au.ne_zero
    have hb_ne : b ≠ 0 := pow_ne_zero 2 ha_ne
    have haq : a ^ q = ω * a := by
      have h : a ^ (q - 1) = ω := rfl
      have h' := congrArg (· * a) h
      rwa [← pow_succ, Nat.sub_add_cancel hq1.le] at h'
    have haq2 : a ^ (q ^ 2) = ω ^ 2 * a := by
      rw [sq, pow_mul, haq, mul_pow, hω_memF, haq]; ring
    have hbq : b ^ q = ω ^ 2 * b := by
      calc b ^ q = (a ^ 2) ^ q := rfl
        _ = (a ^ q) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (ω * a) ^ 2 := by rw [haq]
        _ = ω ^ 2 * b := by rw [mul_pow]
    have hbq2 : b ^ (q ^ 2) = ω * b := by
      have hω2q : (ω ^ 2) ^ q = ω ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hω_memF]
      rw [sq, pow_mul, hbq, mul_pow, hω2q, hbq]
      calc ω ^ 2 * (ω ^ 2 * b) = ω ^ 3 * (ω * b) := by ring
        _ = ω * b := by rw [hω_pow3, one_mul]
    have ha_mem : a ∈ traceInter F E 2 := by
      simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one,
            haq, haq2]
        calc a + ω * a + ω ^ 2 * a = (1 + ω + ω ^ 2) * a := by ring
          _ = 0 := by rw [hω_cyc, zero_mul]
      · rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one]
        change b + b ^ q + b ^ (q ^ 2) = 0
        rw [hbq, hbq2]
        calc b + ω ^ 2 * b + ω * b = (1 + ω + ω ^ 2) * b := by ring
          _ = 0 := by rw [hω_cyc, zero_mul]
    have hb_mem : b ∈ traceInter F E 2 := by
      simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one,
            hbq, hbq2]
        calc b + ω ^ 2 * b + ω * b = (1 + ω + ω ^ 2) * b := by ring
          _ = 0 := by rw [hω_cyc, zero_mul]
      · rw [trace_eq_zero_iff_sum_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, pow_one]
        have hb2q : (b ^ 2) ^ q = ω * b ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, hbq, mul_pow]
          calc (ω ^ 2) ^ 2 * b ^ 2 = ω ^ 3 * ω * b ^ 2 := by ring
            _ = ω * b ^ 2 := by rw [hω_pow3, one_mul]
        have hb2q2 : (b ^ 2) ^ (q ^ 2) = ω ^ 2 * b ^ 2 := by
          rw [show q ^ 2 = q * q by ring, pow_mul, hb2q, mul_pow, hω_memF, hb2q]; ring
        rw [hb2q, hb2q2]
        calc b ^ 2 + ω * b ^ 2 + ω ^ 2 * b ^ 2 = (1 + ω + ω ^ 2) * b ^ 2 := by ring
          _ = 0 := by rw [hω_cyc, zero_mul]
    have h3neF : (3 : F) ≠ 0 := three_ne_zero_of_card_mod_three_ne_zero (by omega)
    have hmul_mem : ∀ c : F, ∀ v : E, v ∈ traceInter F E 2 →
        algebraMap F E c * v ∈ traceInter F E 2 := by
      intro c v hv
      simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      constructor
      · rw [← Algebra.smul_def, map_smul, hv.1, smul_zero]
      · rw [mul_pow, ← map_pow, ← Algebra.smul_def, map_smul, hv.2, smul_zero]
    let Sa : Finset E := Finset.univ.image (fun c : F => algebraMap F E c * a)
    let Sb : Finset E := Finset.univ.image (fun c : F => algebraMap F E c * b)
    have hSa_card : Sa.card = q := by
      rw [Finset.card_image_of_injective _ (fun c1 c2 h =>
        (algebraMap F E).injective (mul_right_cancel₀ ha_ne h)), Finset.card_univ]
    have hSb_card : Sb.card = q := by
      rw [Finset.card_image_of_injective _ (fun c1 c2 h =>
        (algebraMap F E).injective (mul_right_cancel₀ hb_ne h)), Finset.card_univ]
    have hinter_eq : Sa ∩ Sb = {0} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, hxb⟩
        obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp hxa
        obtain ⟨c2, _, heq⟩ := Finset.mem_image.mp hxb
        by_contra hx0
        have hq_lhs : (algebraMap F E c1 * a) ^ q = ω * (algebraMap F E c1 * a) := by
          rw [mul_pow, ← map_pow, FiniteField.pow_card, haq]; ring
        have hq_rhs : (algebraMap F E c2 * b) ^ q = ω ^ 2 * (algebraMap F E c2 * b) := by
          rw [mul_pow, ← map_pow, FiniteField.pow_card, hbq]; ring
        have hωmul : ω * (algebraMap F E c1 * a) = ω ^ 2 * (algebraMap F E c1 * a) := by
          calc ω * (algebraMap F E c1 * a) = (algebraMap F E c1 * a) ^ q := hq_lhs.symm
            _ = (algebraMap F E c2 * b) ^ q := by rw [heq]
            _ = ω ^ 2 * (algebraMap F E c2 * b) := hq_rhs
            _ = ω ^ 2 * (algebraMap F E c1 * a) := by rw [heq]
        have hωeq : ω = ω ^ 2 := mul_right_cancel₀ hx0 hωmul
        exact hω_ne (mul_left_cancel₀ ωu.ne_zero (by rw [mul_one, ← sq]; exact hωeq.symm))
      · rintro rfl
        exact ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩,
               Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
    have hunion_eq : traceInter F E 2 = Sa ∪ Sb := by
      ext x
      simp only [Finset.mem_union]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · left; exact hx0 ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
        · have hu : (x ^ q / x) ^ 3 = 1 := hratio_cube x hx hx0
          have hfac : (x ^ q / x - 1) * (x ^ q / x - ω) * (x ^ q / x - ω ^ 2) = 0 := by
            have hpoly : ∀ y : E,
                (y - 1) * (y - ω) * (y - ω ^ 2) =
                y ^ 3 - (1 + ω + ω ^ 2) * y ^ 2 + (ω + ω ^ 2 + ω ^ 3) * y - ω ^ 3 := fun y => by
              ring
            rw [hpoly, hω_cyc, hω_pow3, hu]
            have hcyc2 : ω + ω ^ 2 + 1 = 0 := by
              rw [add_comm _ (1 : E), ← add_assoc, hω_cyc]
            rw [hcyc2]; ring
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · have hxq : x ^ q = x := (div_eq_one_iff_eq hx0).mp (sub_eq_zero.mp h1)
              obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_pow_card x).mpr hxq
              simp only [traceInter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have htr := hx.1
              rw [← hc, trace_algebraMap_eq, hn, Nat.cast_ofNat] at htr
              have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left h3neF
              rw [hc0, map_zero] at hc
              exact (hx0 hc.symm).elim
            · left
              have hxq : x ^ q = ω * x := (div_eq_iff hx0).mp (sub_eq_zero.mp h2)
              have hfix : (x / a) ^ q = x / a := by
                rw [div_pow, hxq, haq, mul_div_mul_left _ _ ωu.ne_zero]
              obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_pow_card (x / a)).mpr hfix
              exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by
                rw [hc, div_mul_cancel₀ _ ha_ne]⟩
          · right
            have hxq : x ^ q = ω ^ 2 * x := (div_eq_iff hx0).mp (sub_eq_zero.mp h3)
            have hfix : (x / b) ^ q = x / b := by
              rw [div_pow, hxq, hbq, mul_div_mul_left _ _ (pow_ne_zero 2 ωu.ne_zero)]
            obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_pow_card (x / b)).mpr hfix
            exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by
              rw [hc, div_mul_cancel₀ _ hb_ne]⟩
      · rintro (hxa | hxb)
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxa
          exact hmul_mem c a ha_mem
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxb
          exact hmul_mem c b hb_mem
    have hcard_u := Finset.card_union_add_card_inter Sa Sb
    rw [← hunion_eq, hinter_eq, hSa_card, hSb_card, Finset.card_singleton] at hcard_u
    omega

theorem OMA.solution : type_of% @OMA.S_mo_158836_c2.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7, part8⟩
