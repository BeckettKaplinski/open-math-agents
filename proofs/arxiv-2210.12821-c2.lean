import OMAStatements.S_arxiv_2210_12821_c2

/-!
Self-contained finite-field proof of `arxiv-2210.12821-c2`:
- Parent conjuncts (odd q == 2 mod 3, V_2 = 1; odd q == 1 mod 3 with 2 non-cube, V_2 = 0;
  any field with 3 != 0 and 1 + 4 beta^3 = 0, root set {-beta, 2 beta} and distinct).
- Lemma 4.4 (i)-(iii) for odd q (both V_2 and V_1 = (q-1)/2 or N_q).
- Lemma 4.5 (i)-(ii) and equation `eq4:tau` for even q = 2^(2m+1) and q = 2^(2m) (m >= 1).
All proofs use only elementary polynomial factorization, cyclic unit groups,
the cubic extension `AdjoinRoot f` for root-free cubics, and the binary character sum
for `Tr_2(x^3)`. Zero external Lean code.
-/

namespace Arxiv221012821Proof

open Polynomial Finset

section Shared

/-- Intrinsic absolute trace matching `OMA.S_arxiv_2210_12821_c2.absTrace`. -/
private def absTr {K : Type} [Field K] (k : ℕ) (a : K) : K :=
  ∑ i ∈ Finset.range k, a ^ (2 ^ i)

/-- Depressed cubic `X^3 + a X + b`. -/
private noncomputable def depCubic {K : Type} [Field K] (a b : K) : K[X] :=
  X ^ 3 + C a * X + C b

private lemma depCubic_eval {K : Type} [Field K] (a b x : K) :
    (depCubic a b).eval x = x ^ 3 + a * x + b := by
  simp [depCubic]

private lemma depCubic_monic {K : Type} [Field K] (a b : K) :
    (depCubic a b).Monic := by
  unfold depCubic
  have hd : (C a * X + C b : K[X]).degree < (X ^ 3 : K[X]).degree := by
    rw [degree_X_pow]
    calc (C a * X + C b).degree ≤ max (C a * X).degree (C b).degree := degree_add_le _ _
      _ < 3 := by
        refine max_lt ?_ ?_
        · calc (C a * X).degree ≤ (C a).degree + X.degree := degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
            _ < 3 := by norm_num
        · exact lt_of_le_of_lt degree_C_le (by norm_num)
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left hd

private lemma depCubic_natDegree {K : Type} [Field K] (a b : K) :
    (depCubic a b).natDegree = 3 := by
  unfold depCubic
  have hd : (C a * X + C b : K[X]).degree < (X ^ 3 : K[X]).degree := by
    rw [degree_X_pow]
    calc (C a * X + C b).degree ≤ max (C a * X).degree (C b).degree := degree_add_le _ _
      _ < 3 := by
        refine max_lt ?_ ?_
        · calc (C a * X).degree ≤ (C a).degree + X.degree := degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
            _ < 3 := by norm_num
        · exact lt_of_le_of_lt degree_C_le (by norm_num)
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

private lemma depCubic_irreducible_of_no_root {K : Type} [Field K] {a b : K}
    (hno : ∀ x : K, x ^ 3 + a * x + b ≠ 0) : Irreducible (depCubic a b) := by
  have hd := depCubic_natDegree a b
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc, hd]; omega) ?_
  intro x hx; exact hno x (by simpa [IsRoot, depCubic_eval] using hx)

/-- If `K` is finite of cardinality `q` and `depCubic a b` has no root in `K`,
then in `E = AdjoinRoot (depCubic a b)` (of cardinality `q^3`), the Frobenius
conjugates `α, α^q, α^(q^2)` are three distinct roots with Vieta relations. -/
private lemma adjoin_depCubic_vieta {K : Type} [Field K] [Fintype K] {a b : K}
    (hno : ∀ x : K, x ^ 3 + a * x + b ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (ι : K →+* E) (α : E),
      Function.Injective ι ∧
      (∀ x : E, x ^ Fintype.card K = x ↔ ∃ c : K, ι c = x) ∧
      (∀ x : E, x ^ (Fintype.card K) ^ 3 = x) ∧
      α ≠ α ^ Fintype.card K ∧
      α ≠ α ^ (Fintype.card K) ^ 2 ∧
      α ^ Fintype.card K ≠ α ^ (Fintype.card K) ^ 2 ∧
      α + α ^ Fintype.card K + α ^ (Fintype.card K) ^ 2 = 0 ∧
      α * α ^ Fintype.card K + α ^ Fintype.card K * α ^ (Fintype.card K) ^ 2 +
        α ^ (Fintype.card K) ^ 2 * α = ι a ∧
      α * α ^ Fintype.card K * α ^ (Fintype.card K) ^ 2 = -ι b := by
  classical
  have hirr := depCubic_irreducible_of_no_root hno
  letI : Fact (Irreducible (depCubic a b)) := ⟨hirr⟩
  let E := AdjoinRoot (depCubic a b)
  let pb : PowerBasis K E := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 3 := by simp [pb, depCubic_natDegree]
  letI : Module.Finite K E := Module.Finite.of_basis pb.basis
  letI : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.symm.toEquiv
  have hcardE : Fintype.card E = (Fintype.card K) ^ 3 := by
    have h1 := Module.card_eq_pow_finrank (K := K) (V := E)
    have h2 : Module.finrank K E = 3 := by rw [pb.finrank, hdim]
    rw [h2] at h1
    simpa [Nat.card_eq_fintype_card] using h1
  let ι : K →+* E := AdjoinRoot.of (depCubic a b)
  have hinj : Function.Injective ι := ι.injective
  set q := Fintype.card K
  have hq_pow : ∀ x : E, x ^ q ^ 3 = x := fun x => by
    rw [← hcardE]; exact FiniteField.pow_card x
  have hfixed_iff : ∀ x : E, x ^ q = x ↔ ∃ c : K, ι c = x := by
    intro x; constructor
    · intro hx
      let g : E[X] := X ^ q - X
      have hq_pos : 0 < q := Fintype.card_pos
      have hg_ne : g ≠ 0 := by
        intro h0
        have hev := congrArg (fun p : E[X] => p.natDegree) h0
        have hq1 : 1 < q := Fintype.one_lt_card
        have hdg : g.natDegree = q := by
          rw [show g = X ^ q - X from rfl,
            natDegree_sub_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hq1),
            natDegree_X_pow]
        simp [hdg] at hev; omega
      have hdg_le : g.natDegree ≤ q := by
        calc g.natDegree ≤ max (X ^ q : E[X]).natDegree X.natDegree := natDegree_sub_le _ _
          _ ≤ q := by simp; exact Fintype.card_pos
      let S : Finset E := Finset.univ.image ι
      have hS_sub : S ⊆ g.roots.toFinset := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
        simp only [g, eval_sub, eval_pow, eval_X, ← map_pow]
        rw [show q = Fintype.card K from rfl, FiniteField.pow_card, sub_self]
      have hS_card : S.card = q := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      have hroots_le : g.roots.toFinset.card ≤ q :=
        (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hdg_le)
      have heq_set : S = g.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub (by omega)
      have hx_mem : x ∈ g.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
        simp [g, hx]
      rw [← heq_set] at hx_mem
      rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      rw [← map_pow, FiniteField.pow_card]
  -- Frobenius on E preserves K and satisfies `add_pow_card`
  have hadd_q : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := by
    obtain ⟨p, hpK⟩ := CharP.exists K
    haveI : CharP K p := hpK
    have hprK : p.Prime := CharP.char_is_prime K p
    haveI : Fact p.Prime := ⟨hprK⟩
    obtain ⟨pE, hpE⟩ := CharP.exists E
    haveI : CharP E pE := hpE
    have hpe_eq : pE = p := by
      have hd : pE ∣ p := (CharP.cast_eq_zero_iff E pE p).mp (by
        rw [← map_natCast ι, CharP.cast_eq_zero K p, map_zero])
      exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime E pE) hprK).mp hd
    haveI : CharP E p := hpe_eq ▸ hpE
    obtain ⟨n, _, hqn⟩ := FiniteField.card K p
    have hq_eq : q = p ^ (n : ℕ) := by simpa [q, Nat.card_eq_fintype_card] using hqn
    intro u v; rw [hq_eq, add_pow_char_pow]
  have hroot_f : ∀ r : E, r ^ 3 + ι a * r + ι b = 0 → (r ^ q) ^ 3 + ι a * r ^ q + ι b = 0 := by
    intro r hr
    have h := congrArg (fun z : E => z ^ q) hr
    simp only [hadd_q, mul_pow, ← pow_mul, ← map_pow] at h
    rw [show q = Fintype.card K from rfl, zero_pow (Fintype.card_pos (α := K)).ne',
      FiniteField.pow_card, FiniteField.pow_card] at h
    rw [show (r ^ q) ^ 3 = r ^ (3 * q) by rw [← pow_mul, mul_comm]]
    exact h
  let α : E := AdjoinRoot.root (depCubic a b)
  have hα : α ^ 3 + ι a * α + ι b = 0 := by
    have h := AdjoinRoot.eval₂_root (depCubic a b)
    have hev : (X ^ 3 + C a * X + C b : K[X]).eval₂ ι α = α ^ 3 + ι a * α + ι b := by
      simp [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    exact hev.symm.trans h
  let β : E := α ^ q
  let γ : E := α ^ q ^ 2
  have hβ : β ^ 3 + ι a * β + ι b = 0 := hroot_f α hα
  have hγ : γ ^ 3 + ι a * γ + ι b = 0 := by
    have := hroot_f β hβ
    have hβq : β ^ q = γ := by dsimp [β, γ]; rw [← pow_mul, sq]
    rwa [hβq] at this
  have hαβ : α ≠ β := by
    intro he
    obtain ⟨c, hc⟩ := (hfixed_iff α).mp he.symm
    apply hno c
    apply hinj
    rw [map_add, map_add, map_mul, map_pow, hc, map_zero]
    exact hα
  have hαγ : α ≠ γ := by
    intro he
    apply hαβ
    have h1 := congrArg (fun z : E => z ^ q) he
    have hγq : γ ^ q = α := by
      dsimp [γ]; rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hq_pow]
    rw [hγq] at h1
    exact h1.symm
  have hβγ : β ≠ γ := by
    intro he
    apply hαγ
    have h1 := congrArg (fun z : E => z ^ q) he
    have hβq : β ^ q = γ := by dsimp [β, γ]; rw [← pow_mul, sq]
    have hγq : γ ^ q = α := by
      dsimp [γ]; rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hq_pow]
    rw [hβq, hγq] at h1
    exact h1.symm
  have hsum : α + β + γ = 0 := by
    have h12 : (α ^ 2 + α * β + β ^ 2 + ι a) = 0 := by
      have hm : (α - β) * (α ^ 2 + α * β + β ^ 2 + ι a) = 0 := by linear_combination hα - hβ
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hαβ)
    have h13 : (α ^ 2 + α * γ + γ ^ 2 + ι a) = 0 := by
      have hm : (α - γ) * (α ^ 2 + α * γ + γ ^ 2 + ι a) = 0 := by linear_combination hα - hγ
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hαγ)
    have hm : (β - γ) * (α + β + γ) = 0 := by linear_combination h12 - h13
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hβγ)
  have h12 : α ^ 2 + α * β + β ^ 2 + ι a = 0 := by
    have hm : (α - β) * (α ^ 2 + α * β + β ^ 2 + ι a) = 0 := by linear_combination hα - hβ
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hαβ)
  have hpair : α * β + β * γ + γ * α = ι a := by
    linear_combination -h12 + (α + β) * hsum
  have hprod : α * β * γ = -ι b := by
    linear_combination hα - α ^ 2 * hsum + α * hpair
  exact ⟨E, inferInstance, inferInstance, ι, α, hinj, hfixed_iff, hq_pow,
    hαβ, hαγ, hβγ, hsum, hpair, hprod⟩

/-- Reciprocal bijection between `t^3 - 3 β t^2 - 1 = 0` and `s^3 + 3 β s - 1 = 0`. -/
private lemma cubicRoots_ncard_eq_depressed {K : Type} [Field K] (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard =
    {s : K | s ^ 3 + 3 * β * s - 1 = 0}.ncard := by
  refine Set.ncard_congr (fun t _ => t⁻¹) ?_ ?_ ?_
  · intro t ht
    have ht0 : t ≠ 0 := by
      intro h0; simp only [Set.mem_ofPred_eq, h0] at ht
      norm_num at ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    field_simp [ht0]; linear_combination -ht
  · intro t1 t2 _ _ h; exact inv_injective h
  · intro s hs
    have hs0 : s ≠ 0 := by
      intro h0; simp only [Set.mem_ofPred_eq, h0] at hs
      norm_num at hs
    refine ⟨s⁻¹, ?_, inv_inv s⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    field_simp [hs0]; linear_combination -hs

/-- In a finite field with `q % 3 = 2`, `x ↦ x^3` is bijective. -/
private lemma cube_bijective_of_mod3_eq_two {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 3 = 2) : Function.Bijective (fun x : K => x ^ 3) := by
  classical
  have hcop : Nat.Coprime 3 (Fintype.card K - 1) := by
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have : (Fintype.card K - 1) % 3 = 1 := by omega
    rw [Nat.Coprime, Nat.gcd_rec, this]; decide
  have hinj : Function.Injective (fun x : K => x ^ 3) := by
    intro x y hxy
    change x ^ 3 = y ^ 3 at hxy
    by_cases hx : x = 0
    · subst hx; exact (show y = 0 by simpa using hxy.symm).symm
    · have hy : y ≠ 0 := by
        intro hy0; subst hy0; exact hx (by simpa using hxy)
      let u : Kˣ := Units.mk0 x hx * (Units.mk0 y hy)⁻¹
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext; simp only [u, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
        rw [mul_pow, inv_pow, hxy, mul_inv_cancel₀ (pow_ne_zero 3 hy)]
      have hcard_u : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
      have huq : u ^ (Fintype.card K - 1) = 1 := by rw [← hcard_u]; exact pow_card_eq_one
      have hord : orderOf u ∣ Nat.gcd 3 (Fintype.card K - 1) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu3) (orderOf_dvd_of_pow_eq_one huq)
      rw [hcop.gcd_eq_one] at hord
      have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
      have := congrArg (fun v : Kˣ => (v : K)) hu1
      simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one] at this
      exact eq_of_mul_inv_eq_one this
  exact Finite.injective_iff_bijective.mp hinj

/-- In a finite field with `q % 3 = 1`, there exists a primitive cube root of unity `ω`. -/
private lemma exists_prim_cube_root_of_mod3_eq_one {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 3 = 1) :
    ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ ∀ x : K, x ^ 3 = 1 ↔ x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  classical
  have h3 : 3 ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  let ω : K := (u : K)
  have hω3 : ω ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by have hpo := pow_orderOf_eq_one u; rwa [hu] at hpo
    have h2 := congrArg (fun v : Kˣ => (v : K)) h1
    simpa [ω] using h2
  have hω1 : ω ≠ 1 := by
    intro h; have hu1 : u = 1 := Units.ext (by simpa [ω] using h)
    rw [hu1, orderOf_one] at hu; omega
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h; have h2 : u ^ 2 = 1 := Units.ext (by simpa [ω] using h)
    have := orderOf_dvd_of_pow_eq_one h2; rw [hu] at this; norm_num at this
  have hω2_neω : ω ^ 2 ≠ ω := by
    intro h; apply hω1
    have hω0 : ω ≠ 0 := Units.ne_zero u
    exact mul_left_cancel₀ hω0 (by linear_combination h)
  have hsum0 : ω ^ 2 + ω + 1 = 0 := by
    have hm : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hω1)
  refine ⟨ω, hω3, hω1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hm : (x - 1) * ((x - ω) * (x - ω ^ 2)) = 0 := by
      linear_combination hx + (x - x ^ 2) * hsum0 + (x - 1) * hω3
    rcases mul_eq_zero.mp hm with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · rcases mul_eq_zero.mp h with h2 | h3'
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact hω3
    · rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]

/-- Count of `{x : K | x^3 = c}` for `c ≠ 0` when `q % 3 = 1`. -/
private lemma card_cube_eq_of_mod3_eq_one {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 3 = 1) {c : K} (hc : c ≠ 0) [Decidable (∃ r : K, r ^ 3 = c)] :
    {x : K | x ^ 3 = c}.ncard = if ∃ r : K, r ^ 3 = c then 3 else 0 := by
  obtain ⟨ω, hω3, hω1, hω_all⟩ := exists_prim_cube_root_of_mod3_eq_one hmod
  by_cases hex : ∃ r : K, r ^ 3 = c
  · rw [if_pos hex]
    obtain ⟨r, hr⟩ := hex
    have hr0 : r ≠ 0 := fun h0 => hc (by rw [← hr, h0, zero_pow (by norm_num)])
    have hω2_1 : ω ^ 2 ≠ 1 := by
      intro h
      have hω0 : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hω3; exact zero_ne_one hω3
      have := mul_eq_zero.mp (show (ω - 1) * (ω + 1) = 0 by linear_combination h)
      have hωn1 : ω = -1 := by
        rcases this with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hω1
        · exact eq_neg_of_add_eq_zero_left h2
      rw [hωn1] at hω3
      have h20 : (2 : K) = 0 := by linear_combination -hω3
      have : ω = 1 := by rw [hωn1]; linear_combination -h20
      exact hω1 this
    have hω2_ω : ω ^ 2 ≠ ω := by
      intro h; have hω0 : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hω3; exact zero_ne_one hω3
      exact hω1 (mul_left_cancel₀ hω0 (by linear_combination h))
    have hset : {x : K | x ^ 3 = c} = {r, r * ω, r * ω ^ 2} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hdiv : (x * r⁻¹) ^ 3 = 1 := by
          rw [mul_pow, inv_pow, hx, hr]; exact mul_inv_cancel₀ hc
        rcases (hω_all (x * r⁻¹)).mp hdiv with h | h | h
        · exact Or.inl (by calc x = x * r⁻¹ * r := by field_simp [hr0]
            _ = r := by rw [h, one_mul])
        · exact Or.inr (Or.inl (by calc x = x * r⁻¹ * r := by field_simp [hr0]
            _ = r * ω := by rw [h, mul_comm]))
        · exact Or.inr (Or.inr (by calc x = x * r⁻¹ * r := by field_simp [hr0]
            _ = r * ω ^ 2 := by rw [h, mul_comm]))
      · rintro (rfl | rfl | rfl)
        · exact hr
        · rw [mul_pow, hr, hω3, mul_one]
        · rw [mul_pow, hr, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow, mul_one]
    rw [hset]
    have hn1 : r ≠ r * ω := fun h => hω1 (mul_left_cancel₀ hr0 (by linear_combination -h))
    have hn2 : r ≠ r * ω ^ 2 := fun h => hω2_1 (mul_left_cancel₀ hr0 (by linear_combination -h))
    have hn3 : r * ω ≠ r * ω ^ 2 := fun h => hω2_ω (mul_left_cancel₀ hr0 (by linear_combination -h))
    simp [Set.ncard_insert_of_notMem, hn1, hn2, hn3]
  · rw [if_neg hex]
    have hemp : {x : K | x ^ 3 = c} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hex ⟨x, hx⟩
    simp [hemp]

end Shared

section OddField

private lemma three_ne_zero_of_card_mod3_ne_zero {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 3 ≠ 0) : (3 : K) ≠ 0 := by
  intro h3
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpr : p.Prime := CharP.char_is_prime K p
  have hp3 : p = 3 := by
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h3)
    exact (Nat.prime_dvd_prime_iff_eq hpr (by decide)).mp hd
  obtain ⟨n, hn, hcard⟩ := FiniteField.card K p
  rw [hp3] at hcard
  have h3d : 3 ∣ Fintype.card K := by
    have hc : Fintype.card K = 3 ^ (n : ℕ) := by simpa [Nat.card_eq_fintype_card] using hcard
    rw [hc]; exact dvd_pow_self 3 n.ne_zero
  omega

/-- Conjunct 3 (parent verbatim): over any field with `3 ≠ 0`, if `1 + 4 β^3 = 0`
then the roots of `t^3 - 3 β t^2 - 1` are precisely `{-β, 2 β}` and `-β ≠ 2 β`. -/
private lemma double_root_case {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (hΔ : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0] at hΔ; norm_num at hΔ
  refine ⟨?_, ?_⟩
  · ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac : t ^ 3 - 3 * β * t ^ 2 - 1 = (t - 2 * β) ^ 2 * (t + β) := by
      linear_combination -hΔ
    rw [hfac, mul_eq_zero, sq_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (sub_eq_zero.mp h)
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    · rintro (rfl | rfl)
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
  · intro h
    exact mul_ne_zero h3 hβ0 (by linear_combination -h)

/-- Separable depressed cubic `t^3 + a t + b` with 2 distinct roots has a 3rd distinct root. -/
private lemma depCubic_ncard_ne_two_of_sep {K : Type} [Field K] {a b : K}
    (hsep : ∀ r : K, r ^ 3 + a * r + b = 0 → 3 * r ^ 2 + a ≠ 0) :
    {s : K | s ^ 3 + a * s + b = 0}.ncard ≠ 2 := by
  intro hc
  obtain ⟨r1, r2, hne, heq⟩ := Set.ncard_eq_two.mp hc
  have hr1 : r1 ^ 3 + a * r1 + b = 0 := by
    have : r1 ∈ {s : K | s ^ 3 + a * s + b = 0} := by rw [heq]; simp
    exact this
  have hr2 : r2 ^ 3 + a * r2 + b = 0 := by
    have : r2 ∈ {s : K | s ^ 3 + a * s + b = 0} := by rw [heq]; simp
    exact this
  have ha : r1 ^ 2 + r1 * r2 + r2 ^ 2 + a = 0 := by
    have hm : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + a) = 0 := by linear_combination hr1 - hr2
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  let r3 : K := -(r1 + r2)
  have hr3 : r3 ^ 3 + a * r3 + b = 0 := by
    dsimp [r3]; linear_combination hr1 - (2 * r1 + r2) * ha
  have hm3 : r3 ∈ ({r1, r2} : Set K) := by rw [← heq]; exact hr3
  rcases hm3 with h1 | h2
  · apply hsep r1 hr1
    dsimp [r3] at h1
    have hr2_eq : r2 = -2 * r1 := by linear_combination -h1
    rw [hr2_eq] at ha; linear_combination ha
  · apply hsep r2 hr2
    have h2' : -(r1 + r2) = r2 := Set.mem_singleton_iff.mp h2
    have hr1_eq : r1 = -2 * r2 := by linear_combination -h2'
    rw [hr1_eq] at ha; linear_combination ha

/-- For odd `K` and `3 ≠ 0`, `IsSquare (-3 : K) ↔ Fintype.card K % 3 = 1` (assuming `q % 3 ≠ 0`). -/
private lemma isSquare_neg_three_iff {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (hmod : Fintype.card K % 3 ≠ 0) :
    IsSquare (-3 : K) ↔ Fintype.card K % 3 = 1 := by
  have h3 := three_ne_zero_of_card_mod3_ne_zero hmod
  constructor
  · rintro ⟨s, hs⟩
    let ω : K := (-1 + s) / 2
    have hω_sq : ω ^ 2 + ω + 1 = 0 := by
      dsimp [ω]; field_simp [h2]; linear_combination hs.symm
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
    have hω1 : ω ≠ 1 := by
      intro h; rw [h] at hω_sq; norm_num at hω_sq; exact h3 hω_sq
    have hω0 : ω ≠ 0 := by intro h; rw [h] at hω3; exact (@zero_ne_one K _ _) (by simpa using hω3)
    let u : Kˣ := Units.mk0 ω hω0
    have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hω3)
    have hu1 : u ≠ 1 := fun h => hω1 (congrArg (fun v : Kˣ => (v : K)) h)
    have hord3 : orderOf u = 3 := by
      have hd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3'
      · exact absurd (orderOf_eq_one_iff.mp h1) hu1
      · exact h3'
    have hdvd : 3 ∣ Fintype.card K - 1 := by
      classical
      rw [← hord3, ← Fintype.card_units K]; exact orderOf_dvd_card
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  · intro h1
    obtain ⟨ω, hω3, hω1, _⟩ := exists_prim_cube_root_of_mod3_eq_one h1
    have hsum0 : ω ^ 2 + ω + 1 = 0 := by
      have hm : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hω1)
    exact ⟨2 * ω + 1, by linear_combination -4 * hsum0⟩

/-- In a finite field of odd characteristic, `IsSquare` is multiplicative on `Kˣ`. -/
private lemma isSquare_mul_iff_of_odd {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  have hrc : ringChar K ≠ 2 := fun h => h2 (by
    have := (CharP.cast_eq_zero_iff K (ringChar K) 2).mpr (by rw [h])
    simpa using this)
  have hsq_iff : ∀ z : K, z ≠ 0 → (IsSquare z ↔ z ^ (Fintype.card K / 2) = 1) := by
    intro z hz; exact FiniteField.isSquare_iff hrc hz
  have hpm : ∀ z : K, z ≠ 0 → z ^ (Fintype.card K / 2) = 1 ∨ z ^ (Fintype.card K / 2) = -1 := by
    intro z hz
    have hq_odd : Fintype.card K % 2 = 1 := by
      have : Fintype.card K % 2 ≠ 0 := by
        intro he
        obtain ⟨p, hp⟩ := CharP.exists K
        have hpr := CharP.char_is_prime K p
        obtain ⟨n, hn, hc⟩ := FiniteField.card K p
        have hcf : Fintype.card K = p ^ (n : ℕ) := by simpa [Nat.card_eq_fintype_card] using hc
        rw [hcf] at he
        have hp2 : p = 2 := by
          have : 2 ∣ p ^ (n : ℕ) := Nat.dvd_of_mod_eq_zero he
          exact ((Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp ((by decide : Nat.Prime 2).dvd_of_dvd_pow this)).symm
        rw [hp2] at hp; exact h2 (CharP.cast_eq_zero K 2)
      omega
    have hsq : (z ^ (Fintype.card K / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show Fintype.card K / 2 * 2 = Fintype.card K - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    exact mul_eq_zero.mp (show (z ^ (Fintype.card K / 2) - 1) * (z ^ (Fintype.card K / 2) + 1) = 0 by
      linear_combination hsq) |>.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hn1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  rw [hsq_iff (x * y) (mul_ne_zero hx hy), hsq_iff x hx, hsq_iff y hy, mul_pow]
  rcases hpm x hx with hx1 | hxm <;> rcases hpm y hy with hy1 | hym <;>
    simp [*, hn1, hn1.symm]

/-- Core odd-characteristic cubic criterion:
for `1 + 4 β^3 ≠ 0`, `F_β(t) = 0` has 1 root iff `¬IsSquare (-3 * (1 + 4 β^3))`. -/
private lemma odd_cubic_one_root_iff {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {β : K} (hΔ0 : 1 + 4 * β ^ 3 ≠ 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1 ↔ ¬IsSquare (-3 * (1 + 4 * β ^ 3)) := by
  classical
  rw [cubicRoots_ncard_eq_depressed]
  set a : K := 3 * β
  set b : K := -1
  have hdisc : -4 * a ^ 3 - 27 * b ^ 2 = (3 : K) ^ 2 * (-3 * (1 + 4 * β ^ 3)) := by
    dsimp [a, b]; ring
  have hsq_disc : IsSquare (-4 * a ^ 3 - 27 * b ^ 2) ↔ IsSquare (-3 * (1 + 4 * β ^ 3)) := by
    rw [hdisc]
    constructor
    · rintro ⟨w, hw⟩; refine ⟨w / 3, ?_⟩; field_simp [h3]; linear_combination hw
    · rintro ⟨w, hw⟩; exact ⟨3 * w, by linear_combination 9 * hw⟩
  have hsep : ∀ r : K, r ^ 3 + a * r + b = 0 → 3 * r ^ 2 + a ≠ 0 := by
    intro r hr hf
    dsimp [a, b] at hr hf
    have hr2 : r ^ 2 = -β := by
      have : 3 * (r ^ 2 + β) = 0 := by linear_combination hf
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h3)
    have h2βr : 2 * β * r = 1 := by
        have h6 : 3 * (2 * β * r - 1) = 0 := by linear_combination 3 * hr - r * hf
        exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h3)
    have := congrArg (fun z : K => z ^ 2) h2βr
    apply hΔ0; linear_combination -this + 4 * β ^ 2 * hr2
  rw [show (fun s : K => s ^ 3 + 3 * β * s - 1 = 0) = (fun s : K => s ^ 3 + a * s + b = 0) by
    ext s; dsimp [a, b]; ring_nf]
  rw [← hsq_disc]
  constructor
  · intro hc hsq
    obtain ⟨r, heq⟩ := Set.ncard_eq_one.mp hc
    have hr : r ^ 3 + a * r + b = 0 := by
      have : r ∈ {s : K | s ^ 3 + a * s + b = 0} := by rw [heq]; simp
      exact this
    have hfr : 3 * r ^ 2 + a ≠ 0 := hsep r hr
    have hrel : (3 * r ^ 2 + a) ^ 2 * (-3 * r ^ 2 - 4 * a) = -4 * a ^ 3 - 27 * b ^ 2 := by
      have hb : b = -(r ^ 3 + a * r) := eq_neg_of_add_eq_zero_right hr
      rw [hb]; ring
    obtain ⟨w, hw⟩ := hsq
    let d : K := w / (3 * r ^ 2 + a)
    have hd_sq : d ^ 2 = -3 * r ^ 2 - 4 * a := by
      dsimp [d]; field_simp [hfr]; linear_combination hw.symm.trans hrel.symm
    let r2 : K := (-r + d) / 2
    have hr2 : r2 ^ 3 + a * r2 + b = 0 := by
      have hq : r2 ^ 2 + r * r2 + (r ^ 2 + a) = 0 := by
        dsimp [r2]; field_simp [h2]; linear_combination hd_sq
      linear_combination (r2 - r) * hq + hr
    have hr2_mem : r2 ∈ ({r} : Set K) := by rw [← heq]; exact hr2
    have hr2_eq : r2 = r := hr2_mem
    have hd_eq : d = 3 * r := by dsimp [r2] at hr2_eq; field_simp [h2] at hr2_eq; linear_combination hr2_eq
    apply hfr
    have : 4 * (3 * r ^ 2 + a) = 0 := by
      rw [hd_eq] at hd_sq; linear_combination hd_sq
    exact (mul_eq_zero.mp this).resolve_left (by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2)
  · intro hnsq
    have hle3 : {s : K | s ^ 3 + a * s + b = 0}.ncard ≤ 3 := by
      have hsub : {s : K | s ^ 3 + a * s + b = 0} ⊆ ((depCubic a b).roots.toFinset : Set K) := by
        intro s hs; rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (depCubic_monic a b).ne_zero, IsRoot]
        simpa [depCubic_eval] using hs
      calc {s : K | s ^ 3 + a * s + b = 0}.ncard
          ≤ ((depCubic a b).roots.toFinset : Set K).ncard := Set.ncard_le_ncard hsub
        _ = (depCubic a b).roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ (depCubic a b).roots.card := Multiset.toFinset_card_le _
        _ ≤ (depCubic a b).natDegree := card_roots' _
        _ = 3 := depCubic_natDegree a b
    have hne2 : {s : K | s ^ 3 + a * s + b = 0}.ncard ≠ 2 := depCubic_ncard_ne_two_of_sep hsep
    have hne3 : {s : K | s ^ 3 + a * s + b = 0}.ncard ≠ 3 := by
      intro h3c
      obtain ⟨r1, r2, r3, h12, h13, h23, heq⟩ := Set.ncard_eq_three.mp h3c
      have hr1 : r1 ^ 3 + a * r1 + b = 0 := by
        show r1 ∈ {s : K | s ^ 3 + a * s + b = 0}; rw [heq]; simp
      have hr2 : r2 ^ 3 + a * r2 + b = 0 := by
        show r2 ∈ {s : K | s ^ 3 + a * s + b = 0}; rw [heq]; simp
      have hr3 : r3 ^ 3 + a * r3 + b = 0 := by
        show r3 ∈ {s : K | s ^ 3 + a * s + b = 0}; rw [heq]; simp
      have h12' : r1 ^ 2 + r1 * r2 + r2 ^ 2 + a = 0 :=
        (mul_eq_zero.mp (show (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + a) = 0 by linear_combination hr1 - hr2)).resolve_left (sub_ne_zero.mpr h12)
      have h13' : r1 ^ 2 + r1 * r3 + r3 ^ 2 + a = 0 :=
        (mul_eq_zero.mp (show (r1 - r3) * (r1 ^ 2 + r1 * r3 + r3 ^ 2 + a) = 0 by linear_combination hr1 - hr3)).resolve_left (sub_ne_zero.mpr h13)
      have hsum : r1 + r2 + r3 = 0 :=
        (mul_eq_zero.mp (show (r2 - r3) * (r1 + r2 + r3) = 0 by linear_combination h12' - h13')).resolve_left (sub_ne_zero.mpr h23)
      have hpair : r1 * r2 + r2 * r3 + r3 * r1 = a := by linear_combination -h12' + (r1 + r2) * hsum
      have hprod : r1 * r2 * r3 = -b := by linear_combination hr1 - r1 ^ 2 * hsum + r1 * hpair
      apply hnsq
      refine ⟨(r1 - r2) * (r2 - r3) * (r3 - r1), ?_⟩
      have ha_eq : a = r1 * r2 + r2 * r3 + r3 * r1 := hpair.symm
      have hb_eq : b = -(r1 * r2 * r3) := by linear_combination hprod
      rw [ha_eq, hb_eq]
      have : r3 = -(r1 + r2) := eq_neg_of_add_eq_zero_right hsum
      rw [this]; ring
    have hne0 : {s : K | s ^ 3 + a * s + b = 0}.ncard ≠ 0 := by
      intro h0
      have hemp : {s : K | s ^ 3 + a * s + b = 0} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      have hno : ∀ x : K, x ^ 3 + a * x + b ≠ 0 := fun x hx => by
        have : x ∈ {s : K | s ^ 3 + a * s + b = 0} := hx
        rw [hemp] at this; exact this
      obtain ⟨E, _, _, ι, α, hinj, hfix, hq3, _, _, _, hsum, hpair, hprod⟩ := adjoin_depCubic_vieta hno
      set q := Fintype.card K
      let δ : E := (α - α ^ q) * (α ^ q - α ^ q ^ 2) * (α ^ q ^ 2 - α)
      have hadd_q : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := by
        obtain ⟨p, hpK⟩ := CharP.exists K
        haveI : CharP K p := hpK
        have hprK : p.Prime := CharP.char_is_prime K p
        haveI : Fact p.Prime := ⟨hprK⟩
        obtain ⟨pE, hpE⟩ := CharP.exists E
        haveI : CharP E pE := hpE
        have hpe_eq : pE = p := by
          have hd : pE ∣ p := (CharP.cast_eq_zero_iff E pE p).mp (by
            rw [← map_natCast ι, CharP.cast_eq_zero K p, map_zero])
          exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime E pE) hprK).mp hd
        haveI : CharP E p := hpe_eq ▸ hpE
        obtain ⟨n, _, hqn⟩ := FiniteField.card K p
        have hq_eq : q = p ^ (n : ℕ) := by simpa [q, Nat.card_eq_fintype_card] using hqn
        intro u v; rw [hq_eq, add_pow_char_pow]
      have hsub_q : ∀ u v : E, (u - v) ^ q = u ^ q - v ^ q := by
        intro u v
        have h1 := hadd_q (u - v) v
        rw [sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      have hδq : δ ^ q = δ := by
        dsimp [δ]
        simp only [mul_pow, hsub_q]
        have e1 : (α ^ q) ^ q = α ^ q ^ 2 := by rw [← pow_mul, sq]
        have e2 : (α ^ q ^ 2) ^ q = α := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hq3]
        rw [e1, e2]; ring
      obtain ⟨d, hd⟩ := (hfix δ).mp hδq
      apply hnsq
      refine ⟨d, ?_⟩
      apply hinj
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_neg, show ι (d * d) = ι d * ι d from map_mul ι d d, hd]
      have hsq_id : δ ^ 2 = -4 * ι a ^ 3 - 27 * ι b ^ 2 := by
        dsimp [δ]
        have ha_eq : ι a = α * α ^ q + α ^ q * α ^ q ^ 2 + α ^ q ^ 2 * α := hpair.symm
        have hb_eq : ι b = -(α * α ^ q * α ^ q ^ 2) := by linear_combination hprod
        rw [ha_eq, hb_eq]
        have hγ_eq : α ^ q ^ 2 = -(α + α ^ q) := eq_neg_of_add_eq_zero_right hsum
        rw [hγ_eq]; ring
      rw [map_ofNat, map_ofNat]
      linear_combination -hsq_id
    omega

/-- Count of `β` with `1 + 4 β^3 = 0` via the bijection `β ↦ -2 β` to `{c | c^3 = 2}`. -/
private lemma card_disc_zero_eq {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    {β : K | 1 + 4 * β ^ 3 = 0}.ncard = {c : K | c ^ 3 = 2}.ncard := by
  refine Set.ncard_congr (fun β _ => -2 * β) ?_ ?_ ?_
  · intro β hβ; simp only [Set.mem_ofPred_eq] at hβ ⊢; linear_combination -2 * hβ
  · intro b1 b2 _ _ h
    exact mul_left_cancel₀ (neg_ne_zero.mpr h2) h
  · intro c hc
    refine ⟨-c / 2, ?_, by field_simp [h2]⟩
    simp only [Set.mem_ofPred_eq] at hc ⊢
    field_simp [h2]; rw [hc]; ring

/-- Count of squares in `Kˣ` for odd finite field `K`. -/
private lemma card_nonzero_squares {K : Type} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) :
    {u : K | u ≠ 0 ∧ IsSquare u}.ncard = (Fintype.card K - 1) / 2 := by
  classical
  let f : Kˣ → Kˣ := fun x => x ^ 2
  let sqU : Finset Kˣ := Finset.univ.image f
  have hfib : ∀ y ∈ sqU, (Finset.univ.filter (fun x : Kˣ => x ^ 2 = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    have heq : Finset.univ.filter (fun z : Kˣ => z ^ 2 = x ^ 2) = {x, -x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        have h : ((z : K) - x) * ((z : K) + x) = 0 := by
          have := congrArg (fun v : Kˣ => (v : K)) hz
          simp only [Units.val_pow_eq_pow_val] at this; linear_combination this
        rcases mul_eq_zero.mp h with h1 | h2'
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2'))
      · rintro (rfl | rfl) <;> simp
    have hne : x ≠ -x := by
      intro h
      have := congrArg (fun v : Kˣ => (v : K)) h
      simp only [Units.val_neg] at this
      exact mul_ne_zero h2 x.ne_zero (by linear_combination this)
    rw [heq, Finset.card_pair hne]
  have htot := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := sqU)
    (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  have hsum : ∑ y ∈ sqU, (Finset.univ.filter (fun x : Kˣ => x ^ 2 = y)).card = sqU.card * 2 := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hsum, Finset.card_univ, Fintype.card_units] at htot
  have hset : {u : K | u ≠ 0 ∧ IsSquare u} = (sqU.image (fun x : Kˣ => (x : K)) : Set K) := by
    ext u; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, sqU, f]
    constructor
    · rintro ⟨hu, ⟨r, hr⟩⟩
      have hr0 : r ≠ 0 := fun h0 => hu (by rw [hr, h0, mul_zero])
      exact ⟨(Units.mk0 r hr0) ^ 2, ⟨Units.mk0 r hr0, rfl⟩, by simp [hr, sq]⟩
    · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
      exact ⟨(x ^ 2).ne_zero, ⟨(x : K), by simp [sq]⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Units.val_injective]
  omega

/-- Full Lemma 4.4 (i): odd `q ≡ 2 (mod 3)` gives `V_2 = 1` and `V_1 = (q - 1) / 2`. -/
private lemma lemma_4_4_i {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (hmod : Fintype.card K % 3 = 2) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 1 ∧
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1}.ncard = (Fintype.card K - 1) / 2 := by
  have h3 := three_ne_zero_of_card_mod3_ne_zero (K := K) (by omega)
  have hbij := cube_bijective_of_mod3_eq_two hmod
  have hnsq3 : ¬IsSquare (-3 : K) := by
    rw [isSquare_neg_three_iff h2 (by omega)]; omega
  have hV2_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
      {β : K | 1 + 4 * β ^ 3 = 0} := by
    ext β; simp only [Set.mem_ofPred_eq]
    by_cases hΔ : 1 + 4 * β ^ 3 = 0
    · obtain ⟨hset, hne⟩ := double_root_case h3 β hΔ
      simp [hΔ, hset, Set.ncard_pair hne]
    · simp only [hΔ, iff_false]
      rw [cubicRoots_ncard_eq_depressed]
      rw [show (fun s : K => s ^ 3 + 3 * β * s - 1 = 0) = (fun s : K => s ^ 3 + 3 * β * s + (-1) = 0) by ext s; ring_nf]
      refine depCubic_ncard_ne_two_of_sep (a := 3 * β) (b := -1) (fun r hr hf => ?_)
      have hr2 : r ^ 2 = -β := by
        have : 3 * (r ^ 2 + β) = 0 := by linear_combination hf
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h3)
      have h2βr : 2 * β * r = 1 := by
        have h6 : 3 * (2 * β * r - 1) = 0 := by linear_combination 3 * hr - r * hf
        exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h3)
      have := congrArg (fun z : K => z ^ 2) h2βr
      exact hΔ (by linear_combination -this + 4 * β ^ 2 * hr2)
  have hV2 : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 1 := by
    rw [hV2_set, card_disc_zero_eq h2]
    obtain ⟨c, hc⟩ := hbij.2 2
    have hset : {x : K | x ^ 3 = 2} = {c} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hx => hbij.1 (hx.trans hc.symm), fun h => h ▸ hc⟩
    rw [hset, Set.ncard_singleton]
  have hV1_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1} =
      {β : K | 1 + 4 * β ^ 3 ≠ 0 ∧ IsSquare (1 + 4 * β ^ 3)} := by
    ext β; simp only [Set.mem_ofPred_eq]
    by_cases hΔ : 1 + 4 * β ^ 3 = 0
    · obtain ⟨hset, hne⟩ := double_root_case h3 β hΔ
      simp [hΔ, hset, Set.ncard_pair hne]
    · simp only [hΔ, ne_eq, not_false_eq_true, true_and]
      rw [odd_cubic_one_root_iff h2 h3 hΔ, isSquare_mul_iff_of_odd h2 (neg_ne_zero.mpr h3) hΔ]
      tauto
  have hV1 : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1}.ncard = (Fintype.card K - 1) / 2 := by
    rw [hV1_set, ← card_nonzero_squares h2]
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    refine Set.ncard_congr (fun β _ => 1 + 4 * β ^ 3) (fun _ h => h) ?_ ?_
    · intro b1 b2 _ _ h
      have h3e : b1 ^ 3 = b2 ^ 3 := mul_left_cancel₀ h4 (by linear_combination h)
      exact hbij.1 h3e
    · intro u hu
      obtain ⟨β, hβ⟩ := hbij.2 ((u - 1) / 4)
      dsimp only at hβ
      have he : 1 + 4 * β ^ 3 = u := by rw [hβ]; field_simp [h4]; ring
      refine ⟨β, ?_, he⟩
      show 1 + 4 * β ^ 3 ≠ 0 ∧ IsSquare (1 + 4 * β ^ 3)
      rw [he]; exact hu
  exact ⟨hV2, hV1⟩

/-- Full Lemma 4.4 (ii) & (iii): odd `q ≡ 1 (mod 3)` gives `V_2 = 0` or `3`, and `V_1 = N_q`. -/
private lemma lemma_4_4_ii_iii {K : Type} [Field K] [Fintype K] [Decidable (∃ c : K, c ^ 3 = 2)]
    (h2 : (2 : K) ≠ 0) (hmod : Fintype.card K % 3 = 1) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard =
      (if ∃ c : K, c ^ 3 = 2 then 3 else 0) ∧
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1}.ncard =
      {β : K | ¬IsSquare (1 + 4 * β ^ 3)}.ncard := by
  have h3 := three_ne_zero_of_card_mod3_ne_zero (K := K) (by omega)
  have hsq3 : IsSquare (-3 : K) := (isSquare_neg_three_iff h2 (by omega)).mpr hmod
  have hV2_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
      {β : K | 1 + 4 * β ^ 3 = 0} := by
    ext β; simp only [Set.mem_ofPred_eq]
    by_cases hΔ : 1 + 4 * β ^ 3 = 0
    · obtain ⟨hset, hne⟩ := double_root_case h3 β hΔ
      simp [hΔ, hset, Set.ncard_pair hne]
    · simp only [hΔ, iff_false]
      rw [cubicRoots_ncard_eq_depressed]
      rw [show (fun s : K => s ^ 3 + 3 * β * s - 1 = 0) = (fun s : K => s ^ 3 + 3 * β * s + (-1) = 0) by ext s; ring_nf]
      refine depCubic_ncard_ne_two_of_sep (a := 3 * β) (b := -1) (fun r hr hf => ?_)
      have hr2 : r ^ 2 = -β := by
        have : 3 * (r ^ 2 + β) = 0 := by linear_combination hf
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h3)
      have h2βr : 2 * β * r = 1 := by
        have h6 : 3 * (2 * β * r - 1) = 0 := by linear_combination 3 * hr - r * hf
        exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h3)
      have := congrArg (fun z : K => z ^ 2) h2βr
      exact hΔ (by linear_combination -this + 4 * β ^ 2 * hr2)
  have hV2 : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard =
      if ∃ c : K, c ^ 3 = 2 then 3 else 0 := by
    rw [hV2_set, card_disc_zero_eq h2]
    exact card_cube_eq_of_mod3_eq_one hmod h2
  have hV1_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1} =
      {β : K | ¬IsSquare (1 + 4 * β ^ 3)} := by
    ext β; simp only [Set.mem_ofPred_eq]
    by_cases hΔ : 1 + 4 * β ^ 3 = 0
    · obtain ⟨hset, hne⟩ := double_root_case h3 β hΔ
      simp [hΔ, hset, Set.ncard_pair hne]
    · rw [odd_cubic_one_root_iff h2 h3 hΔ, isSquare_mul_iff_of_odd h2 (neg_ne_zero.mpr h3) hΔ]
      tauto
  exact ⟨hV2, congrArg Set.ncard hV1_set⟩

end OddField

section EvenField

private lemma char2_add_self {K : Type} [Field K] (h2 : (2 : K) = 0) (x : K) : x + x = 0 := by
  linear_combination x * h2

private lemma char2_neg_eq {K : Type} [Field K] (h2 : (2 : K) = 0) (x : K) : -x = x := by
  linear_combination -x * h2

private lemma char2_sub_eq_add {K : Type} [Field K] (h2 : (2 : K) = 0) (x y : K) :
    x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq h2]

private lemma char2_add_sq {K : Type} [Field K] (h2 : (2 : K) = 0) (x y : K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination x * y * h2

private lemma char2_add_pow_two_pow {K : Type} [Field K] (h2 : (2 : K) = 0) (n : ℕ) (x y : K) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, char2_add_sq h2, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma char2_three_eq_one {K : Type} [Field K] (h2 : (2 : K) = 0) : (3 : K) = 1 := by
  linear_combination h2

private lemma absTr_add {K : Type} [Field K] (h2 : (2 : K) = 0) (k : ℕ) (x y : K) :
    absTr k (x + y) = absTr k x + absTr k y := by
  simp only [absTr, char2_add_pow_two_pow h2, Finset.sum_add_distrib]

private lemma absTr_sq_add_self {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {k : ℕ} (hcard : Fintype.card K = 2 ^ k) (x : K) :
    absTr k (x ^ 2 + x) = 0 := by
  have hpow : x ^ (2 ^ k) = x := by rw [← hcard]; exact FiniteField.pow_card x
  induction k with
  | zero => simp [absTr]
  | succ n _ =>
    have htele : ∀ m : ℕ, ∑ i ∈ Finset.range m, (x ^ (2 ^ (i + 1)) + x ^ (2 ^ i)) =
        x ^ (2 ^ m) + x := by
      intro m; induction m with
      | zero => simp [char2_add_self h2]
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, add_comm (x ^ (2 ^ (m + 1))) (x ^ (2 ^ m))]
        linear_combination (x ^ (2 ^ m)) * h2
    simp only [absTr, char2_add_pow_two_pow h2]
    have heq : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
      rw [← pow_mul, mul_comm 2, ← pow_succ]
    simp_rw [heq]
    rw [htele (n + 1), hpow, char2_add_self h2]

private lemma absTr_sq {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {k : ℕ} (hcard : Fintype.card K = 2 ^ k) (x : K) :
    absTr k (x ^ 2) = absTr k x := by
  have h := absTr_sq_add_self h2 hcard x
  rw [absTr_add h2] at h
  linear_combination h - absTr k x * h2

private lemma absTr_one {K : Type} [Field K] (h2 : (2 : K) = 0) (k : ℕ) :
    absTr k (1 : K) = if k % 2 = 0 then 0 else 1 := by
  simp only [absTr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    by_cases he : n % 2 = 0
    · rw [if_pos he] at ih; rw [if_neg (by omega), ih, zero_add]
    · rw [if_neg he] at ih; rw [if_pos (by omega), ih]; linear_combination h2

private lemma absTr_zero_or_one {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {k : ℕ} (hcard : Fintype.card K = 2 ^ k) (x : K) :
    absTr k x = 0 ∨ absTr k x = 1 := by
  have hsq : (absTr k x) ^ 2 + absTr k x = 0 := by
    have hpow : ∀ i : ℕ, (x ^ (2 ^ i)) ^ 2 = x ^ (2 ^ (i + 1)) := fun i => by
      rw [← pow_mul, ← pow_succ]
    have hs : (absTr k x) ^ 2 = absTr k (x ^ 2) := by
      unfold absTr
      have hsum_sq : ∀ s : Finset ℕ, (∑ i ∈ s, x ^ (2 ^ i)) ^ 2 = ∑ i ∈ s, (x ^ (2 ^ i)) ^ 2 := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, char2_add_sq h2, ih]
      rw [hsum_sq]
      congr 1; ext i; rw [← pow_mul, ← pow_mul, mul_comm (2 ^ i) 2]
    rw [hs, absTr_sq h2 hcard, char2_add_self h2]
  have hf : absTr k x * (absTr k x + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hf with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1 - h2)

/-- Artin-Schreier theorem for `F_{2^k}`: `Tr_2(x) = 0 ↔ ∃ T, T^2 + T = x`,
and `Tr_2` takes values `0` and `1` equally often (`2^(k-1)` times each). -/
private lemma absTr_zero_iff_and_surj {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card K = 2 ^ k) :
    (∀ x : K, absTr k x = 0 ↔ ∃ T : K, T ^ 2 + T = x) ∧
    (∃ x : K, absTr k x = 1) := by
  classical
  let φ : K →+ K :=
    { toFun := fun T => T ^ 2 + T
      map_zero' := by simp
      map_add' := fun x y => by rw [char2_add_sq h2]; ring }
  let P : K[X] := ∑ i ∈ Finset.range k, X ^ (2 ^ i)
  have hP_eval : ∀ x : K, P.eval x = absTr k x := fun x => by
    simp [P, absTr, eval_finsetSum]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : K[X] => p.coeff (2 ^ (k - 1))) h0
    simp only [P, coeff_zero, finsetSum_coeff, coeff_X_pow] at hcoeff
    have hval : ∑ i ∈ Finset.range k, (if 2 ^ (k - 1) = 2 ^ i then (1 : K) else 0) = 1 := by
      rw [Finset.sum_eq_single (k - 1)]
      · simp
      · intro i hi hne; rw [if_neg]
        intro he; exact hne (Nat.pow_right_injective (by norm_num) he.symm)
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    rw [hval] at hcoeff; exact one_ne_zero hcoeff
  have hP_deg : P.natDegree ≤ 2 ^ (k - 1) := by
    unfold P
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hi; omega)
  have hker_le : (Finset.univ.filter (fun x : K => absTr k x = 0)).card ≤ 2 ^ (k - 1) := by
    have hsub : Finset.univ.filter (fun x : K => absTr k x = 0) ⊆ P.roots.toFinset := by
      intro x hx; rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot, hP_eval]
      exact (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg))
  let im : Finset K := Finset.univ.image φ
  have hfib : ∀ y ∈ im, (Finset.univ.filter (fun T : K => φ T = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨T0, _, rfl⟩
    have heq : Finset.univ.filter (fun T : K => φ T = φ T0) = {T0, T0 + 1} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      constructor
      · intro h
        have hf : (T - T0) * (T - T0 - 1) = 0 := by
          linear_combination h + (-T * T0 - T + T0 ^ 2 + T0) * h2
        rcases mul_eq_zero.mp hf with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (by linear_combination h1)
      · rintro (rfl | rfl)
        · rfl
        · rw [char2_add_sq h2]; linear_combination h2
    have hne : T0 ≠ T0 + 1 := fun h => one_ne_zero (by linear_combination -h)
    rw [heq, Finset.card_pair hne]
  have htot := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := im)
    (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard] at htot
  have him_card : im.card = 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    omega
  have him_sub : im ⊆ Finset.univ.filter (fun x : K => absTr k x = 0) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨T, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, absTr_sq_add_self h2 hcard T⟩
  have him_eq : im = Finset.univ.filter (fun x : K => absTr k x = 0) :=
    Finset.eq_of_subset_of_card_le him_sub (by omega)
  refine ⟨fun x => ?_, ?_⟩
  · have hm : x ∈ im ↔ x ∈ Finset.univ.filter (fun x : K => absTr k x = 0) := by rw [him_eq]
    simp only [im, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hm
    exact hm.symm
  · by_contra hno; push Not at hno
    have hall0 : Finset.univ.filter (fun x : K => absTr k x = 0) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases absTr_zero_or_one h2 hcard x with h | h
      · exact h
      · exact absurd h (hno x)
    rw [hall0, Finset.card_univ, hcard] at hker_le
    have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- In char 2, `t^3 + β t^2 + 1 = 0` has exactly 1 root iff `Tr_2(β^3) = Tr_2(1) + 1`,
and never has 2 distinct roots. -/
private lemma even_cubic_counts {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card K = 2 ^ k) (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard ≠ 2 ∧
    ({t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1 ↔ absTr k (β ^ 3) = absTr k 1 + 1) := by
  have h3 := char2_three_eq_one h2
  -- Work via `cubicRoots_ncard_eq_depressed` directly!
  have hcard_eq : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard =
      {s : K | s ^ 3 + β * s + 1 = 0}.ncard := by
    rw [cubicRoots_ncard_eq_depressed]
    congr 1; ext s; simp [h3, char2_sub_eq_add h2]
  rw [hcard_eq]
  have hsep : ∀ r : K, r ^ 3 + β * r + 1 = 0 → 3 * r ^ 2 + β ≠ 0 := by
    intro r hr hf
    rw [h3, one_mul] at hf
    have : (1 : K) = 0 := by linear_combination hr - r * hf
    exact one_ne_zero this
  refine ⟨depCubic_ncard_ne_two_of_sep hsep, ?_⟩
  have hAS := (absTr_zero_iff_and_surj h2 hk hcard).1
  have htr_rel : ∀ r : K, r ^ 3 + β * r + 1 = 0 →
      absTr k (β ^ 3) = absTr k 1 + absTr k ((r⁻¹) ^ 3) := by
    intro r hr
    have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    have hβ_eq : β = r ^ 2 + r⁻¹ := by field_simp [hr0]; linear_combination hr - (r ^ 3 + 1) * h2
    have hβ3 : β ^ 3 = (r ^ 3) ^ 2 + r ^ 3 + 1 + (r⁻¹) ^ 3 := by
      rw [hβ_eq]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
      have h1 : (r ^ 2 + r⁻¹) ^ 3 =
          r ^ 6 + 3 * r ^ 3 * (r * r⁻¹) + 3 * (r * r⁻¹) ^ 2 + (r⁻¹) ^ 3 := by ring
      rw [h1, hrr, h3]; ring
    rw [hβ3, absTr_add h2, absTr_add h2, absTr_sq_add_self h2 hcard (r ^ 3), zero_add]
  have htr_quad : ∀ r : K, r ^ 3 + β * r + 1 = 0 →
      ((∃ s : K, s ≠ r ∧ s ^ 3 + β * s + 1 = 0) ↔ absTr k ((r⁻¹) ^ 3) = 0) := by
    intro r hr
    have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    rw [hAS]
    constructor
    · rintro ⟨s, hsr, hs⟩
      have hq : s ^ 2 + r * s + r⁻¹ = 0 := by
        have hm : (s - r) * (s ^ 2 + r * s + r ^ 2 + β) = 0 := by linear_combination hs - hr
        have h1 : s ^ 2 + r * s + r ^ 2 + β = 0 := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hsr)
        have h2' : r ^ 2 + β = r⁻¹ := by field_simp [hr0]; linear_combination hr - h2
        linear_combination h1 - h2'
      refine ⟨s * r⁻¹, ?_⟩
      field_simp [hr0]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
      linear_combination r * hq - h2 - hrr
    · rintro ⟨T, hT⟩
      refine ⟨T * r, ?_, ?_⟩
      · intro hTr
        have hT1 : T = 1 := mul_right_cancel₀ hr0 (by linear_combination hTr)
        rw [hT1] at hT
        have : (r⁻¹) ^ 3 = 0 := by linear_combination -hT + h2
        exact inv_ne_zero hr0 ((pow_eq_zero_iff (by norm_num)).mp this)
      · have hq : (T * r) ^ 2 + r * (T * r) + r⁻¹ = 0 := by
          have : r ^ 2 * (T ^ 2 + T - (r⁻¹) ^ 3) = 0 := by rw [hT, sub_self, mul_zero]
          field_simp [hr0] at this ⊢; linear_combination this + h2
        have h2' : r ^ 2 + β = r⁻¹ := by field_simp [hr0]; linear_combination hr - h2
        have h1 : (T * r) ^ 2 + r * (T * r) + r ^ 2 + β = 0 := by
          linear_combination hq + h2'
        linear_combination (T * r - r) * h1 + hr
  constructor
  · intro hc
    obtain ⟨r, heq⟩ := Set.ncard_eq_one.mp hc
    have hr : r ^ 3 + β * r + 1 = 0 := by
      show r ∈ {s : K | s ^ 3 + β * s + 1 = 0}; rw [heq]; simp
    have hno : ¬∃ s : K, s ≠ r ∧ s ^ 3 + β * s + 1 = 0 := by
      rintro ⟨s, hsr, hs⟩
      have : s ∈ ({r} : Set K) := by rw [← heq]; exact hs
      exact hsr this
    have hne0 : absTr k ((r⁻¹) ^ 3) ≠ 0 := fun h0 => hno ((htr_quad r hr).mpr h0)
    have h1 : absTr k ((r⁻¹) ^ 3) = 1 := (absTr_zero_or_one h2 hcard _).resolve_left hne0
    rw [htr_rel r hr, h1]
  · intro htr1
    have hno_empty : {s : K | s ^ 3 + β * s + 1 = 0}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hno : ∀ x : K, x ^ 3 + β * x + 1 ≠ 0 := fun x hx => by
        have : x ∈ {s : K | s ^ 3 + β * s + 1 = 0} := hx
        rw [hemp] at this; exact this
      obtain ⟨E, _, _, ι, α, hinj, hfix, hq3, _, _, _, hsum, hpair, hprod⟩ := adjoin_depCubic_vieta hno
      have h2E : (2 : E) = 0 := by rw [← map_ofNat ι 2, h2, map_zero]
      set q := Fintype.card K
      let γ : E := α ^ q ^ 2
      let u : E := α ^ 2 * α ^ q + (α ^ q) ^ 2 * γ + γ ^ 2 * α
      let v : E := α * (α ^ q) ^ 2 + α ^ q * γ ^ 2 + γ * α ^ 2
      have hadd_q : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
        rw [hcard, char2_add_pow_two_pow h2E]
      have huq : u ^ q = u := by
        dsimp [u, γ]
        simp only [hadd_q, mul_pow]
        have e1 : (α ^ q) ^ q = α ^ q ^ 2 := by rw [← pow_mul, sq]
        have e2 : (α ^ q ^ 2) ^ q = α := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hq3]
        have e3 : (α ^ 2) ^ q = (α ^ q) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        have e4 : ((α ^ q) ^ 2) ^ q = (α ^ q ^ 2) ^ 2 := by rw [← pow_mul, mul_comm 2 q, pow_mul, e1]
        have e5 : ((α ^ q ^ 2) ^ 2) ^ q = α ^ 2 := by rw [← pow_mul, mul_comm 2 q, pow_mul, e2]
        rw [e1, e2, e3, e4, e5]; ring
      obtain ⟨c, hc⟩ := (hfix u).mp huq
      have huv_add : u + v = 1 := by
        dsimp [u, v]
        have h1 : (α + α ^ q) * (α ^ q + γ) * (γ + α) = u + v := by
          dsimp [u, v]; linear_combination (α * α ^ q * γ) * h2E
        rw [← h1]
        have hsum' : α + α ^ q + γ = 0 := hsum
        have h1' : α + α ^ q = γ := by linear_combination hsum' - γ * h2E
        have h2' : α ^ q + γ = α := by linear_combination hsum' - α * h2E
        have h3' : γ + α = α ^ q := by linear_combination hsum' - α ^ q * h2E
        rw [h1', h2', h3']
        linear_combination hprod + (by simp [char2_neg_eq h2E] : -ι 1 = 1)
      have huv_mul : u * v = ι (β ^ 3 + 1) := by
        rw [map_add, map_pow, map_one]
        have hβ_eq : ι β = α * α ^ q + α ^ q * γ + γ * α := hpair.symm
        rw [hβ_eq]
        dsimp [u, v]
        have h1 : ι 1 = 1 := map_one ι
        have hp1 : α * α ^ q * γ = 1 := by rw [hprod, map_one, char2_neg_eq h2E]
        have hs1 : α + α ^ q + γ = 0 := hsum
        have h3_id : (α * α ^ q + α ^ q * γ + γ * α) ^ 3 + 1 =
            (α ^ 2 * α ^ q + (α ^ q) ^ 2 * γ + γ ^ 2 * α) * (α * (α ^ q) ^ 2 + α ^ q * γ ^ 2 + γ * α ^ 2) := by
          have hg : γ = α + α ^ q := by linear_combination -hs1 + γ * h2E
          rw [hg] at hp1 ⊢
          linear_combination (-(α * α ^ q * (α + α ^ q)) - 1) * (hp1 - 1) +
            (2 * α * (α ^ q) ^ 5 + 10 * α ^ 2 * (α ^ q) ^ 4 + 16 * α ^ 3 * (α ^ q) ^ 3 +
             10 * α ^ 4 * (α ^ q) ^ 2 + 2 * α ^ 5 * α ^ q) * h2E
        rw [h3_id]
      have hc_eq : c ^ 2 + c = β ^ 3 + 1 := by
        apply hinj; rw [map_add, map_pow, hc, ← huv_mul]
        have hv : v = u + 1 := by linear_combination huv_add - u * h2E
        rw [hv]; ring
      have htr0 : absTr k (β ^ 3 + 1) = 0 := (hAS (β ^ 3 + 1)).mpr ⟨c, hc_eq⟩
      rw [absTr_add h2, htr1] at htr0
      have : (1 : K) = 0 := by linear_combination htr0 - absTr k 1 * h2
      exact one_ne_zero this
    obtain ⟨r, hr⟩ := hno_empty
    have htr_r : absTr k ((r⁻¹) ^ 3) = 1 := by
      have h := htr_rel r hr
      rw [htr1] at h
      linear_combination -h
    have hno_other : ∀ s : K, s ^ 3 + β * s + 1 = 0 → s = r := by
      intro s hs; by_contra hne
      have := (htr_quad r hr).mp ⟨s, hne, hs⟩
      rw [htr_r] at this; exact one_ne_zero this
    have hset : {s : K | s ^ 3 + β * s + 1 = 0} = {r} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨hno_other s, fun h => h ▸ hr⟩
    rw [hset, Set.ncard_singleton]

/-- Binary character sum `S = ∑ x : K, (-1)^{Tr_2(x^3)}` satisfies
`S^2 = q * ∑_{z : z^4 = z} (-1)^{Tr_2(z^3)}`. -/
private lemma even_cube_char_sum_sq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) = 0) {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card K = 2 ^ k) :
    let χ : K → ℤ := fun a => if absTr k a = 0 then 1 else -1
    (∑ x : K, χ (x ^ 3)) ^ 2 =
      (Fintype.card K : ℤ) * ∑ z ∈ Finset.univ.filter (fun z : K => z ^ 4 = z), χ (z ^ 3) := by
  intro χ
  have hχ_mul : ∀ a b : K, χ (a + b) = χ a * χ b := fun a b => by
    dsimp [χ]; rw [absTr_add h2]
    rcases absTr_zero_or_one h2 hcard a with ha | ha <;>
    rcases absTr_zero_or_one h2 hcard b with hb | hb <;>
    simp [ha, hb, char2_add_self h2]
  have hχ_sum : ∀ c : K, ∑ x : K, χ (c * x) = if c = 0 then (Fintype.card K : ℤ) else 0 := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [χ, absTr]
    · rw [if_neg hc]
      obtain ⟨x0, hx0⟩ := (absTr_zero_iff_and_surj h2 hk hcard).2
      have hshift : ∑ x : K, χ (c * x) = -∑ x : K, χ (c * x) := by
        calc ∑ x : K, χ (c * x)
            = ∑ x : K, χ (c * (x + c⁻¹ * x0)) := by
              exact (Equiv.sum_comp (Equiv.addRight (c⁻¹ * x0)) (fun x => χ (c * x))).symm
          _ = ∑ x : K, χ (c * x) * χ x0 := by
              congr 1; ext x; rw [mul_add, mul_inv_cancel_left₀ hc, hχ_mul]
          _ = ∑ x : K, -χ (c * x) := by
              congr 1; ext x; simp [χ, hx0]
          _ = -∑ x : K, χ (c * x) := Finset.sum_neg_distrib (f := fun x => χ (c * x))
      omega
  have hcube_add : ∀ x z : K, (x + z) ^ 3 + x ^ 3 = z ^ 3 + (z * x ^ 2 + z ^ 2 * x) := fun x z => by
    linear_combination (z * x ^ 2 + z ^ 2 * x + x ^ 3) * h2
  have htr_lin : ∀ z x : K, absTr k (z * x ^ 2 + z ^ 2 * x) =
      absTr k ((z ^ (2 ^ (k - 1)) + z ^ 2) * x) := fun z x => by
    rw [add_mul, absTr_add h2, absTr_add h2]
    congr 1
    · rw [← absTr_sq h2 hcard (z ^ (2 ^ (k - 1)) * x)]
      rw [mul_pow, ← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega,
        ← hcard, FiniteField.pow_card z]
  have hz_cond : ∀ z : K, z ^ (2 ^ (k - 1)) + z ^ 2 = 0 ↔ z ^ 4 = z := fun z => by
    have hsq_eq : (z ^ (2 ^ (k - 1)) + z ^ 2) ^ 2 = z + z ^ 4 := by
      rw [char2_add_sq h2, ← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega,
        ← hcard, FiniteField.pow_card z, ← pow_mul]
    constructor
    · intro h; have := congrArg (· ^ 2) h; rw [zero_pow (by norm_num), hsq_eq] at this
      linear_combination this - z * h2
    · intro h
      have : (z ^ (2 ^ (k - 1)) + z ^ 2) ^ 2 = 0 := by rw [hsq_eq, h, char2_add_self h2]
      exact sq_eq_zero_iff.mp this
  calc (∑ x : K, χ (x ^ 3)) ^ 2
      = ∑ x : K, ∑ y : K, χ (x ^ 3) * χ (y ^ 3) := by rw [sq, Finset.sum_mul_sum]
    _ = ∑ x : K, ∑ z : K, χ (x ^ 3) * χ ((x + z) ^ 3) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => χ (x ^ 3) * χ (y ^ 3))).symm
    _ = ∑ z : K, ∑ x : K, χ (z ^ 3) * χ ((z ^ (2 ^ (k - 1)) + z ^ 2) * x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← hχ_mul, show x ^ 3 + (x + z) ^ 3 = (x + z) ^ 3 + x ^ 3 by ring,
          hcube_add, hχ_mul]
        congr 1; dsimp [χ]; rw [htr_lin]
    _ = ∑ z : K, χ (z ^ 3) * (if z ^ 4 = z then (Fintype.card K : ℤ) else 0) := by
        congr 1; ext z; rw [← Finset.mul_sum, hχ_sum]; simp [hz_cond]
    _ = (Fintype.card K : ℤ) * ∑ z ∈ Finset.univ.filter (fun z : K => z ^ 4 = z), χ (z ^ 3) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        congr 1; ext z; split_ifs <;> ring

/-- Full Lemma 4.5 (i): even `q = 2^(2m + 1)` gives `V_2 = 0` and `V_1 = q / 2`. -/
private lemma lemma_4_5_i {K : Type} [Field K] [Fintype K] (m : ℕ)
    (h2 : (2 : K) = 0) (hcard : Fintype.card K = 2 ^ (2 * m + 1)) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0 ∧
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1}.ncard = Fintype.card K / 2 := by
  classical
  set k := 2 * m + 1
  have hk : 1 ≤ k := by omega
  have htr1 : absTr k (1 : K) = 1 := by rw [absTr_one h2]; simp [k]
  refine ⟨?_, ?_⟩
  · have hemp : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (even_cubic_counts h2 hk hcard β).1
    simp [hemp]
  · have hmod : Fintype.card K % 3 = 2 := by
      rw [hcard]
      have : ∀ j : ℕ, 2 ^ (2 * j + 1) % 3 = 2 := by
        intro j; induction j with
        | zero => decide
        | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]; omega
      exact this m
    have hSsq := even_cube_char_sum_sq h2 hk hcard
    have hbij := cube_bijective_of_mod3_eq_two hmod
    have hz_set : Finset.univ.filter (fun z : K => z ^ 4 = z) = {0, 1} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        by_cases hz : z = 0
        · exact Or.inl hz
        · have hz3 : z ^ 3 = 1 := mul_right_cancel₀ hz (by rw [one_mul]; simpa [pow_succ] using h)
          exact Or.inr (hbij.1 (by simpa using hz3))
      · rintro (rfl | rfl) <;> norm_num
    dsimp only at hSsq
    rw [hz_set, Finset.sum_pair zero_ne_one] at hSsq
    have hS0 : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) = 0 := by
      have h0tr : absTr k (0 : K) = 0 := by simp [absTr]
      have : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) ^ 2 = 0 := by
        rw [hSsq, show (0 : K) ^ 3 = 0 by norm_num, show (1 : K) ^ 3 = 1 by norm_num, h0tr, htr1]
        norm_num
      exact sq_eq_zero_iff.mp this
    have hV1_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1} =
        ((Finset.univ.filter (fun β : K => absTr k (β ^ 3) = 0)) : Set K) := by
      ext β; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(even_cubic_counts h2 hk hcard β).2, htr1, char2_add_self h2]
    rw [hV1_set, Set.ncard_coe_finset]
    have hsum_eq : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) =
        2 * ((Finset.univ.filter (fun x : K => absTr k (x ^ 3) = 0)).card : ℤ) - (Fintype.card K : ℤ) := by
      have h1 : ∀ x : K, (if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) =
          2 * (if absTr k (x ^ 3) = 0 then (1 : ℤ) else 0) - 1 := fun x => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [hsum_eq] at hS0
    omega

/-- Full Lemma 4.5 (ii) and eq. `eq4:tau`: even `q = 2^(2m)` (`m ≥ 1`) gives
`V_2 = 0`, `V_1 = T_q`, and `T_q = 2^(2m - 1) + (-2)^m`. -/
private lemma lemma_4_5_ii {K : Type} [Field K] [Fintype K] (m : ℕ)
    (h2 : (2 : K) = 0) (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ (2 * m)) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0 ∧
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1}.ncard =
      {β : K | absTr (2 * m) (β ^ 3) = 1}.ncard ∧
    ({β : K | absTr (2 * m) (β ^ 3) = 1}.ncard : ℤ) = 2 ^ (2 * m - 1) + (-2 : ℤ) ^ m := by
  classical
  set k := 2 * m
  have hk : 1 ≤ k := by omega
  have htr1 : absTr k (1 : K) = 0 := by rw [absTr_one h2]; simp [k]
  have hV2 : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0 := by
    have hemp : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (even_cubic_counts h2 hk hcard β).1
    simp [hemp]
  have hV1_set : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 1} =
      {β : K | absTr k (β ^ 3) = 1} := by
    ext β; simp only [Set.mem_ofPred_eq]
    rw [(even_cubic_counts h2 hk hcard β).2, htr1, zero_add]
  have hmod : Fintype.card K % 3 = 1 := by
    rw [hcard]
    have : ∀ j : ℕ, 2 ^ (2 * j) % 3 = 1 := by
      intro j; induction j with
      | zero => decide
      | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; omega
    exact this m
  have hSsq := even_cube_char_sum_sq h2 hk hcard
  obtain ⟨ω, hω3, hω1, hω_all⟩ := exists_prim_cube_root_of_mod3_eq_one hmod
  have hω2_1 : ω ^ 2 ≠ 1 := by
    intro h
    have hω0 : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hω3; exact zero_ne_one hω3
    have hf : (ω + 1) ^ 2 = 0 := by rw [char2_add_sq h2, h, one_pow, char2_add_self h2]
    exact hω1 (by linear_combination sq_eq_zero_iff.mp hf - h2)
  have hω2_ω : ω ^ 2 ≠ ω := by
    intro h; have hω0 : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hω3; exact zero_ne_one hω3
    exact hω1 (mul_left_cancel₀ hω0 (by linear_combination h))
  have hz_set : Finset.univ.filter (fun z : K => z ^ 4 = z) = {0, 1, ω, ω ^ 2} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hz : z = 0
      · exact Or.inl hz
      · have hz3 : z ^ 3 = 1 := mul_right_cancel₀ hz (by rw [one_mul]; simpa [pow_succ] using h)
        exact Or.inr ((hω_all z).mp hz3)
    · rintro (rfl | rfl | hz | hz)
      · norm_num
      · norm_num
      · rw [hz, show ω ^ 4 = ω ^ 3 * ω by ring, hω3, one_mul]
      · rw [hz, show (ω ^ 2) ^ 4 = (ω ^ 3) ^ 2 * ω ^ 2 by ring, hω3, one_pow, one_mul]
  have hω_nz : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hω3; exact zero_ne_one hω3
  have hω2_nz : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_nz
  have hz_card : (Finset.univ.filter (fun z : K => z ^ 4 = z)).card = 4 := by
    rw [hz_set]
    simp [Finset.card_insert_of_notMem, zero_ne_one, hω_nz.symm, hω2_nz.symm, hω1.symm, hω2_1.symm, hω2_ω.symm]
  have hSsq_val : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) ^ 2 = ((2 : ℤ) ^ (m + 1)) ^ 2 := by
    rw [hSsq, hcard]
    have hsum4 : ∑ z ∈ Finset.univ.filter (fun z : K => z ^ 4 = z),
        (if absTr k (z ^ 3) = 0 then (1 : ℤ) else -1) = 4 := by
      have hall1 : ∀ z ∈ Finset.univ.filter (fun z : K => z ^ 4 = z),
          (if absTr k (z ^ 3) = 0 then (1 : ℤ) else -1) = 1 := by
        intro z hz; rw [hz_set] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · simp [absTr]
        · simp [htr1]
        · simp [hω3, htr1]
        · rw [show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3]; simp [htr1]
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, hz_card]; norm_num
    rw [hsum4]; push_cast
    rw [show k = 2 * m from rfl, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add,
      show 2 * m + 2 = (m + 1) * 2 by ring, pow_mul]
  -- Sign via `S ≡ 1 (mod 3)`: `x ↦ x^3` is 3-to-1 on `K*`!
  have hS_mod3 : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) % 3 = 1 := by
    let χ : K → ℤ := fun a => if absTr k a = 0 then 1 else -1
    let im : Finset K := (Finset.univ.erase (0 : K)).image (fun x : K => x ^ 3)
    have hfib : ∀ c ∈ im, (Finset.univ.filter (fun x : K => x ^ 3 = c)).card = 3 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hcard3 := card_cube_eq_of_mod3_eq_one hmod (pow_ne_zero 3 hx0)
      rw [if_pos (⟨x, rfl⟩ : ∃ r : K, r ^ 3 = x ^ 3)] at hcard3
      simpa [Set.ncard_eq_toFinset_card'] using hcard3
    have hsum_nz : ∑ x ∈ Finset.univ.erase (0 : K), χ (x ^ 3) = 3 * ∑ c ∈ im, χ c := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.erase (0 : K)) (t := im) (g := fun x : K => x ^ 3)
        (f := fun x : K => χ (x ^ 3))
        (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rw [← hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hpt : ∀ x ∈ (Finset.univ.erase (0 : K)).filter (fun x : K => x ^ 3 = c),
          χ (x ^ 3) = χ c := fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      have heq_f : (Finset.univ.erase (0 : K)).filter (fun x : K => x ^ 3 = c) =
          Finset.univ.filter (fun x : K => x ^ 3 = c) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        intro hx0; rw [hx0, zero_pow (by norm_num)] at h
        rcases Finset.mem_image.mp hc with ⟨y, hy, hyc⟩
        exact (Finset.mem_erase.mp hy).1 ((pow_eq_zero_iff (by norm_num)).mp (hyc.trans h.symm))
      rw [heq_f, hfib c hc]; push_cast; ring
    have hsum_all : ∑ x : K, χ (x ^ 3) = 1 + 3 * ∑ c ∈ im, χ c := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : K => χ (x ^ 3)) (Finset.mem_univ 0), hsum_nz]
      simp [χ, absTr]
    show (∑ x : K, χ (x ^ 3)) % 3 = 1
    rw [hsum_all]; omega
  have hS_val : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) = (-2 : ℤ) ^ (m + 1) := by
    set S := ∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1
    have hpm : S = (2 : ℤ) ^ (m + 1) ∨ S = -(2 : ℤ) ^ (m + 1) := sq_eq_sq_iff_eq_or_eq_neg.mp hSsq_val
    have hmod_neg2 : ((-2 : ℤ) ^ (m + 1)) % 3 = 1 := by
      have : ∀ j : ℕ, ((-2 : ℤ) ^ j) % 3 = 1 := by
        intro j; induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      exact this (m + 1)
    by_cases he : Even (m + 1)
    · have hpow_eq : (-2 : ℤ) ^ (m + 1) = (2 : ℤ) ^ (m + 1) := he.neg_pow 2
      rw [hpow_eq] at hmod_neg2 ⊢
      rcases hpm with h | h
      · exact h
      · exfalso; omega
    · have hodd : Odd (m + 1) := Nat.not_even_iff_odd.mp he
      have hpow_eq : (-2 : ℤ) ^ (m + 1) = -(2 : ℤ) ^ (m + 1) := hodd.neg_pow 2
      rw [hpow_eq] at hmod_neg2 ⊢
      rcases hpm with h | h
      · exfalso; omega
      · exact h
  have hTq_val : ({β : K | absTr k (β ^ 3) = 1}.ncard : ℤ) = 2 ^ (2 * m - 1) + (-2 : ℤ) ^ m := by
    have hset_t : {β : K | absTr k (β ^ 3) = 1} =
        ((Finset.univ.filter (fun β : K => absTr k (β ^ 3) = 1)) : Set K) := by
      ext β; simp
    rw [hset_t, Set.ncard_coe_finset]
    have hsum_eq : (∑ x : K, if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) =
        (Fintype.card K : ℤ) - 2 * ((Finset.univ.filter (fun x : K => absTr k (x ^ 3) = 1)).card : ℤ) := by
      have h1 : ∀ x : K, (if absTr k (x ^ 3) = 0 then (1 : ℤ) else -1) =
          1 - 2 * (if absTr k (x ^ 3) = 1 then (1 : ℤ) else 0) := fun x => by
        rcases absTr_zero_or_one h2 hcard (x ^ 3) with hx | hx <;> simp [hx] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [hsum_eq, hcard] at hS_val
    push_cast at hS_val
    have h2pow : (2 : ℤ) ^ (2 * m) = 2 * (2 : ℤ) ^ (2 * m - 1) := by
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
    have hneg2 : (-2 : ℤ) ^ (m + 1) = -2 * (-2 : ℤ) ^ m := by rw [pow_succ]; ring
    linarith
  exact ⟨hV2, congrArg Set.ncard hV1_set, hTq_val⟩

end EvenField

end Arxiv221012821Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821_c2.main := by
  refine ⟨fun K _ _ h2 hmod => (Arxiv221012821Proof.lemma_4_4_i h2 hmod).1,
    fun K _ _ h2 hmod hnc => by
      classical
      have h := (Arxiv221012821Proof.lemma_4_4_ii_iii h2 hmod).1
      rw [if_neg hnc] at h; exact h,
    fun K _ h3 β hΔ => Arxiv221012821Proof.double_root_case h3 β hΔ,
    fun K _ _ h2 hmod => (Arxiv221012821Proof.lemma_4_4_i h2 hmod).2,
    fun K _ _ h2 hmod _ => by
      classical
      exact (Arxiv221012821Proof.lemma_4_4_ii_iii h2 hmod).2,
    fun K _ _ h2 hmod hc => by
      classical
      obtain ⟨h1, h2'⟩ := Arxiv221012821Proof.lemma_4_4_ii_iii h2 hmod
      rw [if_pos hc] at h1; exact ⟨h1, h2'⟩,
    fun K _ _ m h2 hcard => Arxiv221012821Proof.lemma_4_5_i m h2 hcard,
    fun K _ _ m h2 hm hcard => Arxiv221012821Proof.lemma_4_5_ii m h2 hm hcard⟩
