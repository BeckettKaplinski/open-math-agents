import OMAStatements.S_arxiv_2304_05299

-- Reduction arxiv-2304.05299.R1 of Feynman symmetries of the Martin and $c_2$ invariants of regular graphs
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2304_05299_R1

open MeasureTheory
variable {V E I : Type}

-- A connected set of minimal size cannot contain two copies of one edge.
lemma edge_bound [Finite V] (G : E → V × V) (T : Finset E)
    (h : (SimpleGraph.fromRel (fun u v => ∃ e ∈ T, G e = (u, v))).Connected) :
    Nat.card V ≤ T.card + 1 := by
  classical
  let f : E → Sym2 V := fun e => s((G e).1, (G e).2)
  have hs : (SimpleGraph.fromRel (fun u v => ∃ e ∈ T, G e = (u, v))).edgeSet ⊆
      (↑(T.image f) : Set (Sym2 V)) := by
    intro a
    induction a using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      rintro ⟨_, (⟨e, he, heq⟩ | ⟨e, he, heq⟩)⟩
      · exact Finset.mem_image.mpr ⟨e, he, by simp [f, heq]⟩
      · exact Finset.mem_image.mpr ⟨e, he, by simp [f, heq, Sym2.eq_swap]⟩
  have hb := h.card_vert_le_card_edgeSet_add_one
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at hc
  exact hb.trans (Nat.add_le_add_right (hc.trans Finset.card_image_le) 1)

lemma project_tree [Finite V] [DecidableEq E] (G : E → V × V) (T : Finset (E × I)) :
    (T.card + 1 = Nat.card V ∧
      (SimpleGraph.fromRel (fun u v => ∃ e ∈ T, G e.1 = (u, v))).Connected) ↔
    (((T.image Prod.fst).card + 1 = Nat.card V ∧
      (SimpleGraph.fromRel (fun u v => ∃ e ∈ T.image Prod.fst, G e = (u, v))).Connected) ∧
     Set.InjOn Prod.fst (T : Set (E × I))) := by
  have eq : (fun u v => ∃ e ∈ T, G e.1 = (u, v)) =
      (fun u v => ∃ e ∈ T.image Prod.fst, G e = (u, v)) := by
    funext u v
    apply propext
    exact (Finset.exists_mem_image (s := T) (f := Prod.fst) (p := fun e => G e = (u,v))).symm
  rw [eq, ← Finset.card_image_iff]
  constructor
  · rintro ⟨ht, hc⟩
    have h := edge_bound G (T.image Prod.fst) hc
    have he : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
    exact ⟨⟨by omega, hc⟩, by omega⟩
  · rintro ⟨⟨ht, hc⟩, he⟩
    exact ⟨by omega, hc⟩

-- The fiber over each balanced list consists of independent bijections
-- from the copies of each edge onto the rows in which it occurs.
lemma copy_count [Fintype E] [Fintype I] [DecidableEq E] (P : Finset E → Prop) (r : ℕ) :
    Nat.card {T : I → Finset (E × Fin r) //
      (∀ i, P ((T i).image Prod.fst) ∧ Set.InjOn Prod.fst (T i : Set (E × Fin r))) ∧
      ∀ e, ∃! i, e ∈ T i} =
    Nat.card {B : I → Finset E // (∀ i, P (B i)) ∧
      ∀ e, Nat.card {i // e ∈ B i} = r} * (r.factorial ^ Fintype.card E) := by
  classical
  let A := {T : I → Finset (E × Fin r) //
      (∀ i, P ((T i).image Prod.fst) ∧ Set.InjOn Prod.fst (T i : Set (E × Fin r))) ∧
      ∀ e, ∃! i, e ∈ T i}
  let D := {B : I → Finset E // (∀ i, P (B i)) ∧
      ∀ e, Nat.card {i // e ∈ B i} = r}
  let F (b : D) := (e : E) → (Fin r ≃ {i // e ∈ b.val i})
  let row (b : D) (f : F b) (i : I) := Finset.univ.filter
      (fun q : E × Fin r => (f q.1 q.2).val = i)
  have mem (b : D) (f : F b) (i : I) (q : E × Fin r) :
      q ∈ row b f i ↔ (f q.1 q.2).val = i := by simp [row]
  have proj (b : D) (f : F b) (i : I) : (row b f i).image Prod.fst = b.val i := by
    ext e
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨u, j⟩, h, rfl⟩
      rw [← (mem _ _ _ _).mp h]
      exact (f u j).property
    · intro h
      obtain ⟨j,hj⟩ := (f e).surjective ⟨i,h⟩
      exact ⟨(e,j), (mem _ _ _ _).mpr (congrArg Subtype.val hj), rfl⟩
  let pack : (Σ b : D, F b) → A := fun ⟨b,f⟩ =>
    ⟨row b f, fun i => ⟨by rw [proj]; exact b.property.1 i, by
      rintro ⟨u,j⟩ hx ⟨v,k⟩ hy he
      change u = v at he
      subst v
      have h : j = k := (f u).injective (Subtype.ext
        (((mem b f i _).mp hx).trans ((mem b f i _).mp hy).symm))
      rw [h]⟩, fun e => ⟨(f e.1 e.2).val, (mem _ _ _ _).mpr rfl,
        fun i h => ((mem _ _ _ _).mp h).symm⟩⟩
  have inj : Function.Injective pack := by
    rintro ⟨b,f⟩ ⟨c,g⟩ h
    have he : row b f = row c g := congrArg Subtype.val h
    have hbc : b = c := by
      apply Subtype.ext
      funext i
      rw [← proj b f i, ← proj c g i, he]
    subst c
    have hfg : f = g := by
      funext e
      apply Equiv.ext
      intro j
      apply Subtype.ext
      apply (mem b f _ (e,j)).mp
      rw [he]
      exact (mem b g _ _).mpr rfl
    rw [hfg]
  have surj : Function.Surjective pack := by
    rintro ⟨T, ht, hu⟩
    let B : I → Finset E := fun i => (T i).image Prod.fst
    choose k hk using fun e => (hu e).exists
    have iff_k (e : E × Fin r) (i : I) : e ∈ T i ↔ k e = i :=
      ⟨fun h => (hu e).unique (hk e) h, fun h => h ▸ hk e⟩
    let a (e : E) : Fin r → {i // e ∈ B i} := fun j =>
      ⟨k (e,j), Finset.mem_image.mpr ⟨(e,j), hk _, rfl⟩⟩
    have bij (e : E) : Function.Bijective (a e) := by
      constructor
      · intro j l h
        have h' : k (e,j) = k (e,l) := congrArg Subtype.val h
        exact congrArg Prod.snd ((ht (k (e,l))).2 ((iff_k _ _).mpr h') (hk (e,l)) rfl)
      · rintro ⟨i,hi⟩
        obtain ⟨⟨u,j⟩,hj,h⟩ := Finset.mem_image.mp hi
        change u = e at h
        subst u
        exact ⟨j, Subtype.ext ((iff_k _ _).mp hj)⟩
    let b : D := ⟨B, fun i => (ht i).1, fun e => by
      rw [← Nat.card_congr (Equiv.ofBijective (a e) (bij e)), Nat.card_fin]⟩
    let f : F b := fun e => Equiv.ofBijective (a e) (bij e)
    refine ⟨⟨b,f⟩, Subtype.ext ?_⟩
    change row b f = T
    funext i
    ext q
    rw [mem, iff_k]
    rfl
  change Nat.card A = Nat.card D * _
  rw [← Nat.card_congr (Equiv.ofBijective pack ⟨inj,surj⟩)]
  have hF (b : D) : Nat.card (F b) = r.factorial ^ Fintype.card E := by
    dsimp only [F]
    rw [Nat.card_pi]
    have h (e : E) : Nat.card (Fin r ≃ {i // e ∈ b.val i}) = r.factorial := by
      have hc := b.property.2 e
      rw [Nat.card_eq_fintype_card] at hc
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hc).symm,
        Fintype.card_fin]
    simp only [h, Finset.prod_const, Finset.card_univ]
  let := Fintype.ofFinite D
  rw [Nat.card_sigma]
  simp only [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

-- The diagonal count of Panzer and Yeats, arXiv 2304.05299, Corollary 5.20,
-- in the complement convention and with ordered rows.
open MvPolynomial

lemma balanced_coeff [Fintype E] [DecidableEq E] (P : Finset E → Prop) [DecidablePred P] (r : ℕ) :
    Nat.card {B : Fin (2 * r) → Finset E // (∀ i, P (B i)) ∧
      ∀ e, Nat.card {i // e ∈ B i} = r} =
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r))
      ((∑ T ∈ Finset.univ.powerset.filter P,
        ∏ e ∈ Finset.univ \ T, (X e : MvPolynomial E ℕ)) ^ (2*r)) := by
  classical
  let A := {T : Finset E // P T}
  let I := Fin (2*r)
  let exp (T : A) : E →₀ ℕ := ∑ e ∈ Finset.univ \ T.val, Finsupp.single e 1
  have hexp (T : A) (e : E) : exp T e = if e ∈ T.val then 0 else 1 := by
    simp [exp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  let d : E →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => r)
  have heq (B : I → A) : (∑ i, exp (B i)) = d ↔
      ∀ e, Nat.card {i // e ∈ (B i).val} = r := by
    rw [Finsupp.ext_iff]
    refine forall_congr' (fun e => ?_)
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => e ∈ (B i).val)
    have hi : (Finset.univ : Finset I).card = 2*r := by simp [I]
    have hd : d e = r := by simp [d]
    rw [Finsupp.finsetSum_apply, hd, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hh (i : I) : exp (B i) e = if ¬ e ∈ (B i).val then 1 else 0 := by
      simp [hexp]
    simp_rw [hh]
    rw [Finset.sum_boole, Nat.cast_id]
    omega
  have hp : (∑ T ∈ Finset.univ.powerset.filter P,
      ∏ e ∈ Finset.univ \ T, (X e : MvPolynomial E ℕ)) =
      ∑ T : A, monomial (exp T) 1 := by
    rw [Finset.sum_subtype _ (p := P) (fun T => by simp)]
    apply Finset.sum_congr rfl
    intro T _
    exact (monomial_sum_one _ _).symm
  have hpow : (∑ T : A, (monomial (exp T) 1 : MvPolynomial E ℕ)) ^ (2*r) =
      ∑ B : I → A, monomial (∑ i, exp (B i)) 1 := by
    rw [← Fin.prod_const]
    rw [Fintype.prod_sum (κ := fun _ : I => A) (fun _ T => monomial (exp T) (1 : ℕ))]
    simp_rw [monomial_sum_one]
  rw [hp, hpow, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun T => ⟨(fun i => ⟨T.val i, T.property.1 i⟩),
    (heq _).mpr T.property.2⟩) ?_
  constructor
  · intro T U h
    exact Subtype.ext (funext fun i => congrArg (fun b => (b.val i).val) h)
  · rintro ⟨B,hB⟩
    exact ⟨⟨fun i => (B i).val, fun i => (B i).property, (heq B).mp hB⟩, rfl⟩

-- Recover the factorial exponent by reducing the diagonal at r*p modulo p.
-- No growth estimate or existence theorem for two disjoint trees is needed.
lemma diagonal_mod [Fintype E] (Q : MvPolynomial E ℕ) (r p : ℕ) (hp : p.Prime) :
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r*p)) (Q ^ (2*(r*p))) ≡
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q ^ (2*r)) [MOD p] := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hs : (Finsupp.equivFunOnFinite.symm (fun _ : E => r*p)) =
       p • Finsupp.equivFunOnFinite.symm (fun _ => r) := by
    ext i
    simp [mul_comm]
  rw [← ZMod.natCast_eq_natCast_iff, hs, ← mul_assoc, pow_mul]
  change (Nat.castRingHom (ZMod p)) _ = (Nat.castRingHom (ZMod p)) _
  rw [← coeff_map, ← coeff_map, map_pow, ← expand_zmod, coeff_expand_smul p hp.ne_zero]

lemma exponent_le {C D : ℕ → ℕ} {a b : ℕ}
    (h : ∀ r, 0 < r → C r * r.factorial ^ a = D r * r.factorial ^ b)
    (hc : ∀ r p, p.Prime → C (r*p) ≡ C r [MOD p])
    (hpos : ∃ r, 0 < r ∧ 0 < C r) : b ≤ a := by
  obtain ⟨r, hr, hcr⟩ := hpos
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (C r + 1)
  by_contra! hlt
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hlt
  have he := h (r*p) (Nat.mul_pos hr hp.pos)
  rw [hl, add_assoc a l 1, pow_add, mul_comm ((r*p).factorial ^ a),
      ← mul_assoc] at he
  have hdiv : p ∣ C (r*p) := by
    rw [Nat.mul_right_cancel (pow_pos (Nat.factorial_pos _) a) he]
    exact dvd_mul_of_dvd_right (dvd_pow (hp.dvd_factorial.mpr
      (Nat.le_mul_of_pos_left _ hr)) (by omega)) _
  have hz := (hc r p hp).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)
  exact Nat.not_dvd_of_pos_of_lt hcr hbig (Nat.modEq_zero_iff_dvd.mp hz)

lemma cancel_factorials {C D : ℕ → ℕ} {a b : ℕ}
    (h : ∀ r, 0 < r → C r * r.factorial ^ a = D r * r.factorial ^ b)
    (hc : ∀ r p, p.Prime → C (r*p) ≡ C r [MOD p])
    (hd : ∀ r p, p.Prime → D (r*p) ≡ D r [MOD p])
    (r : ℕ) (hr : 0 < r) : C r = D r := by
  have he := h r hr
  by_cases hz : C r = 0
  · rw [hz, zero_mul] at he
    exact hz.trans ((mul_eq_zero.mp he.symm).resolve_right
      (pow_pos (Nat.factorial_pos r) b).ne').symm
  have hdz : D r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact (mul_ne_zero hz (pow_pos (Nat.factorial_pos r) a).ne') he
  have hab : a = b := Nat.le_antisymm
    (exponent_le (fun i hi => (h i hi).symm) hd ⟨r,hr,Nat.pos_of_ne_zero hdz⟩)
    (exponent_le h hc ⟨r,hr,Nat.pos_of_ne_zero hz⟩)
  rw [hab] at he
  exact Nat.mul_right_cancel (pow_pos (Nat.factorial_pos _) b) he

lemma partition_diagonal [Finite V] [Fintype E] [DecidableEq E] (G : E → V × V)
    (P : Finset E → Prop) [DecidablePred P]
    (hP : ∀ T, P T ↔ T.card + 1 = Nat.card V ∧
      (SimpleGraph.fromRel (fun u v => ∃ e ∈ T, G e = (u, v))).Connected) (r : ℕ) :
    Nat.card {T : Fin (2*r) → Finset (E × Fin r) //
      (∀ i, (T i).card + 1 = Nat.card V ∧
        (SimpleGraph.fromRel (fun u v => ∃ e ∈ T i, G e.1 = (u,v))).Connected) ∧
      ∀ e, ∃! i, e ∈ T i} =
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r))
      ((∑ T ∈ Finset.univ.powerset.filter P,
        ∏ e ∈ Finset.univ \ T, (X e : MvPolynomial E ℕ)) ^ (2*r)) *
    r.factorial ^ Fintype.card E := by
  rw [← balanced_coeff, ← copy_count]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun T => and_congr_left' ?_
  exact forall_congr' fun i => by rw [project_tree, hP]

-- A character sum isolates the central exponent in the interval [0, 2*r].
lemma unit_sum {p r k : ℕ} [Fact (Nat.Prime p)] (hr : r < p-1) (hk : k ≤ 2*r) :
    (∑ a : (ZMod p)ˣ, (a : ZMod p)^k / (a : ZMod p)^r) =
    if k = r then -1 else 0 := by
  have eq (a : (ZMod p)ˣ) : (a : ZMod p)^k / (a : ZMod p)^r =
      (a : ZMod p)^(k+(p-1-r)) := by
    rw [div_eq_iff (pow_ne_zero _ a.ne_zero), ← pow_add, add_assoc,
        Nat.sub_add_cancel hr.le, pow_add, ZMod.pow_card_sub_one_eq_one a.ne_zero, mul_one]
  have he : p-1 ∣ k + (p-1-r) ↔ k = r := by
    constructor
    · intro h
      have hle := Nat.le_of_dvd (by omega : 0 < k + (p-1-r)) h
      obtain ⟨l,hl⟩ := h
      have hl' : l < 2 := by
        by_contra! e
        have ht := Nat.mul_le_mul_left (p-1) e
        omega
      interval_cases l <;> simp at hl <;> omega
    · rintro rfl
      rw [Nat.add_sub_of_le hr.le]
  simp_rw [eq]
  simp only [FiniteField.sum_pow_units, ZMod.card, he]

lemma multiaffine [Fintype E] [DecidableEq E] (A : Finset (Finset E)) (e : E) :
    degreeOf e (∑ T ∈ A, ∏ j ∈ Finset.univ \ T, (X j : MvPolynomial E ℕ)) ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ => ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [degreeOf_X, Finset.sum_ite_eq]
  split <;> simp

lemma torus_sum [Fintype E] [DecidableEq E] (Q : MvPolynomial E ℕ) (hQ : ∀ e, degreeOf e Q ≤ 1)
    {p r : ℕ} [Fact (Nat.Prime p)] (hr : r < p-1) :
    (∑ x : E → (ZMod p)ˣ,
      ((eval₂Hom (Nat.castRingHom (ZMod p)) (fun e => ↑(x e)) Q)^2 /
        ∏ e, (x e : ZMod p))^r) =
    (↑(coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q^(2*r))) : ZMod p) *
      (-1)^Fintype.card E := by
  classical
  let d := Finsupp.equivFunOnFinite.symm (fun _ : E => r)
  let f (x : E → (ZMod p)ˣ) (m : E →₀ ℕ) (e : E) :=
    (x e : ZMod p)^(m e) / (x e : ZMod p)^r
  have term (x : E → (ZMod p)ˣ) :
      ((eval₂Hom (Nat.castRingHom (ZMod p)) (fun e => ↑(x e)) Q)^2 /
        ∏ e, (x e : ZMod p))^r =
      ∑ m ∈ (Q ^ (2*r)).support,
        (↑(coeff m (Q ^ (2*r))) : ZMod p) * ∏ e, f x m e := by
    rw [div_pow, ← pow_mul, ← map_pow, coe_eval₂Hom, eval₂_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (_ * m.prod (fun e k => (x e : ZMod p)^k)) / _ = _
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_div_assoc]
    simp only [f, Finset.prod_div_distrib, Finset.prod_pow, Nat.coe_castRingHom]
  have mon (m : E →₀ ℕ) (hm : m ∈ (Q^(2*r)).support) :
      (∑ x : E → (ZMod p)ˣ, ∏ e, f x m e) =
      ∏ e, (if m e = r then (-1 : ZMod p) else 0) := by
    unfold f
    rw [← Fintype.prod_sum (κ := fun _ : E => (ZMod p)ˣ)
       (fun e a => (a : ZMod p)^(m e) / (a : ZMod p)^r)]
    refine Finset.prod_congr rfl fun e _ => unit_sum hr ?_
    exact (monomial_le_degreeOf e hm).trans
      ((degreeOf_pow_le _ _ _).trans (by simpa using Nat.mul_le_mul_left (2*r) (hQ e)))
  simp_rw [term]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single d]
  · by_cases h : d ∈ (Q^(2*r)).support
    · rw [mon d h]
      simp [d]
    · have hd := not_ne_iff.mp (mt mem_support_iff.mpr h)
      change _ = (↑(coeff d (Q^(2*r))) : ZMod p) * _
      simp [hd]
  · intro m hm hne
    rw [mon m hm]
    obtain ⟨e, he⟩ := Function.ne_iff.mp (show (fun e => m e) ≠ (fun _ => r) from
      fun h => hne (Finsupp.ext (fun i => by simpa [d] using congrFun h i)))
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he), mul_zero]
  · intro h
    have hd := not_ne_iff.mp (mt mem_support_iff.mpr h)
    simp [hd]

-- A polynomial of degree below p - 1 - r has vanishing r-th moment.
lemma fiber_moment {U W : Type} [Fintype U] [Fintype W]
    {p r : ℕ} [Fact (Nat.Prime p)] (P : Polynomial (ZMod p)) (hrp : P.natDegree + r + 1 < p)
    (f : U → ZMod p) (g : W → ZMod p)
    (h : ∀ a : ZMod p,
      (↑(Nat.card {u // f u = a}) : ZMod p) - ↑(Nat.card {w // g w = a}) = P.eval a) :
    ∑ u, (f u)^r = ∑ w, (g w)^r := by
  classical
  have eq {A : Type} [Fintype A] (l : A → ZMod p) :
      (∑ i, (l i)^r) = ∑ a : ZMod p, (↑(Nat.card {i // l i = a}) : ZMod p) * a^r := by
    rw [← Fintype.sum_fiberwise l (fun i => (l i)^r)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ex (i : {i // l i = a}) : (l i.val)^r = a^r := by rw [i.property]
    simp_rw [ex]
    simp
  rw [eq f, eq g, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, h, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp_rw [mul_assoc, ← pow_add]
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ ?_, mul_zero]
  rw [ZMod.card]
  have := Finset.mem_range.mp hi
  omega

-- Choose a prime above both integer coefficients. Equality modulo that prime
-- now determines the two natural numbers.
lemma diagonal_recovery {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Q : MvPolynomial A ℕ) (R : MvPolynomial B ℕ) (hQ : ∀ e, degreeOf e Q ≤ 1)
    (hR : ∀ e, degreeOf e R ≤ 1) (hs : Nat.card A = Nat.card B)
    (h : ∀ k : ℕ, ∃ (p : ℕ) (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      let f (x : A → (ZMod p)ˣ) :=
        eval₂ (Nat.castRingHom (ZMod p)) (fun j => ↑(x j)) Q ^ 2 / (∏ j, (x j : ZMod p))
      let g (x : B → (ZMod p)ˣ) :=
        eval₂ (Nat.castRingHom (ZMod p)) (fun j => ↑(x j)) R ^ 2 / (∏ j, (x j : ZMod p))
      ∃ P : Polynomial (ZMod p), P.natDegree + k + 1 < p ∧
        ∀ a, (↑(Nat.card {x // f x = a}) : ZMod p) - ↑(Nat.card {x // g x = a}) = P.eval a)
    (r : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q ^ (2*r)) =
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (R ^ (2*r)) := by
  let u := coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q ^ (2*r))
  let v := coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (R ^ (2*r))
  obtain ⟨p, hp, P, hk, hP⟩ := h (r + u + v)
  let : Fact p.Prime := ⟨hp⟩
  have hr : r < p-1 := by omega
  have hm := fiber_moment (r := r) P (by omega) _ _ hP
  simp only [Nat.card_eq_fintype_card] at hs
  have he : (u : ZMod p) * (-1)^Fintype.card B = (v : ZMod p) * (-1)^Fintype.card B := by
    have h1 := torus_sum Q hQ hr
    rw [hs] at h1
    exact h1.symm.trans (hm.trans (torus_sum R hR hr))
  have hmod : u ≡ v [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_right_cancel₀ (by simp) he)
  exact hmod.eq_of_lt_of_lt (by omega) (by omega)

-- Layer integration with logarithmic density. Keep the infinite-value case.
open Set ENNReal

lemma length_pos (b : ℝ≥0∞) :
    volume ({t : ℝ | ENNReal.ofReal t < b} ∩ Ioi 0) = b := by
  by_cases hb : b = ∞
  · subst b
    simp [Real.volume_Ioi]
  have h : {t : ℝ | ENNReal.ofReal t < b} ∩ Ioi 0 = Ioo 0 b.toReal := by
    ext t
    exact ⟨fun ht => ⟨ht.2, (ENNReal.ofReal_lt_iff_lt_toReal
      (le_of_lt ht.2) hb).mp ht.1⟩, fun ht =>
      ⟨(ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht.1) hb).mpr ht.2, ht.1⟩⟩
  rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hb]

lemma weighted_layers {A : Type} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    (w f : A → ℝ≥0∞) (hw : Measurable w) (hf : Measurable f)
    (hp : ∀ᵐ x ∂μ, w x ≠ 0 ∧ w x ≠ ∞) :
    ∫⁻ x, f x ∂μ = ∫⁻ t : ℝ in Ioi 0,
      ∫⁻ x in {x | ENNReal.ofReal t < w x * f x}, (w x)⁻¹ ∂μ := by
  let g (x : A) (t : ℝ) :=
    Set.indicator {s : ℝ | ENNReal.ofReal s < w x * f x} (fun _ => (w x)⁻¹) t
  have hg : Measurable (Function.uncurry g) := by
    have hm : MeasurableSet {z : A × ℝ | ENNReal.ofReal z.2 < w z.1 * f z.1} :=
      measurableSet_lt measurable_snd.ennreal_ofReal ((hw.mul hf).comp measurable_fst)
    exact (hw.inv.comp measurable_fst).indicator hm
  have hi : (∫⁻ x, f x ∂μ) = ∫⁻ x, ∫⁻ t : ℝ in Ioi 0, g x t ∂volume ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hp] with x hx
    dsimp only [g]
    have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < w x * f x} :=
      measurableSet_lt measurable_id.ennreal_ofReal measurable_const
    rw [setLIntegral_indicator hm,
      setLIntegral_const, length_pos, ENNReal.inv_mul_cancel_left hx.1 hx.2]
  rw [hi, lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro t
  exact lintegral_indicator (measurableSet_lt measurable_const (hw.mul hf)) _

lemma period_layers [Fintype E] [DecidableEq E] (Q : MvPolynomial E ℕ) (e : E) :
    let A := {j // j ≠ e} → ℝ
    let μ := volume.restrict {x : A | ∀ j, 0 < x j}
    let w (x : A) := ENNReal.ofReal (∏ j, x j)
    let f (x : A) := (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
      (fun j => if h : j = e then 1 else x ⟨j,h⟩) Q) ^ 2)⁻¹
    (∫⁻ x, f x ∂μ) = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x in
      {x | ENNReal.ofReal t < w x * f x}, (w x)⁻¹ ∂μ := by
  intro A μ w f
  refine weighted_layers μ w f ?_ ?_ ?_
  · exact (show Continuous (fun x : A => ∏ j, x j) by fun_prop).measurable.ennreal_ofReal
  · let v (x : A) (j) := if h : j = e then (1 : ℝ) else x ⟨j,h⟩
    have hv : Continuous v := by
      apply continuous_pi
      intro j
      by_cases h : j = e
      · simp [v, h, continuous_const]
      · simpa [v, h] using (continuous_apply (A := fun _ : {j // j ≠ e} => ℝ) (⟨j,h⟩ : {j // j ≠ e}))
    have hm : Measurable (fun x => eval₂ (Nat.castRingHom ℝ) (v x) Q) := by
      simp_rw [eval₂_eq_eval_map]
      exact ((continuous_eval _).comp hv).measurable
    exact (hm.ennreal_ofReal.pow_const 2).inv
  · have hm : MeasurableSet {x : A | ∀ j, 0 < x j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
    filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    exact ⟨(ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => hx i)).ne', ENNReal.ofReal_ne_top⟩

-- Compare the real and natural coefficient conventions, also allowing
-- different enumerations of the same finite edge set.
open scoped Classical

lemma change_scalars [Finite E] (P : Finset E → Prop) (e : E)
    (iE : Fintype E) (dE : DecidableEq E) (dP : DecidablePred P)
    (iJ : Fintype {j // j ≠ e}) :
    (let _ := Classical.typeDecidableEq E
     let _ : DecidablePred P := fun t => Classical.propDecidable (P t)
     let _ := Fintype.ofFinite {j // j ≠ e}
     let Q : MvPolynomial E ℝ :=
       let _ := Fintype.ofFinite E
       ∑ T ∈ Finset.univ.powerset.filter P, ∏ j ∈ Finset.univ \ T, X j
     ∫⁻ x : {j // j ≠ e} → ℝ in {x | ∀ j, 0 < x j},
       (ENNReal.ofReal (eval (fun j => if h : j = e then 1 else x ⟨j,h⟩) Q) ^ 2)⁻¹) =
    (let _ := iE
     let _ := dE
     let _ := dP
     let _ := iJ
     let Q : MvPolynomial E ℕ :=
       ∑ T ∈ Finset.univ.powerset.filter P, ∏ j ∈ Finset.univ \ T, X j
     ∫⁻ x : {j // j ≠ e} → ℝ in {x | ∀ j, 0 < x j},
       (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
        (fun j => if h : j = e then 1 else x ⟨j,h⟩) Q) ^ 2)⁻¹) := by
  have hi : iE = Fintype.ofFinite E := Subsingleton.elim _ _
  have hj : iJ = Fintype.ofFinite {j // j ≠ e} := Subsingleton.elim _ _
  have hd : dE = Classical.typeDecidableEq E := Subsingleton.elim _ _
  have hp : dP = (fun t => Classical.propDecidable (P t)) := Subsingleton.elim _ _
  subst iE iJ dE dP
  simp only [eval₂_eq_eval_map, map_sum, map_prod, map_X]

-- H1 is the real level-set problem.  The statistic in logarithmic measure
-- is the reciprocal of the graph Laurent polynomial.  See C. D. Long,
-- Sparse reconstruction of Laurent polynomial periods and Mellin integrals,
-- hexagon 2612.02228v2, Theorem 1 and Lemma 11.  Bool indexes the two graphs.
def H1 : Prop := by
  classical
  exact ∀ (n m : Bool → ℕ) (G : ∀ i, Fin (m i) → Fin (n i) × Fin (n i)),
    (∀ i, (∀ w, (Finset.univ.filter (fun e => (G i e).1 = w)).card +
      (Finset.univ.filter (fun e => (G i e).2 = w)).card = 4) ∧
      ∀ S : Finset (Fin (n i)), S.Nonempty → S ≠ Finset.univ →
        let c := (Finset.univ.filter (fun e =>
          ((G i e).1 ∈ S ∧ (G i e).2 ∉ S) ∨ ((G i e).2 ∈ S ∧ (G i e).1 ∉ S))).card
        4 ≤ c ∧ (c = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card (Fin (n i)))) →
    ∀ v : ∀ i, Fin (n i),
    let E := fun i => {e // (G i e).1 ≠ v i ∧ (G i e).2 ≠ v i}
    let V := fun i => {w // w ≠ v i}
    let g (i) (e : E i) : V i × V i :=
      (⟨(G i e.val).1,e.property.1⟩, ⟨(G i e.val).2,e.property.2⟩)
    let Q (i) : MvPolynomial (E i) ℕ := ∑ T ∈ Finset.univ.powerset.filter (fun T =>
      T.card + 1 = Nat.card (V i) ∧
      (SimpleGraph.fromRel (fun a b => ∃ e ∈ T, g i e = (a,b))).Connected),
        ∏ e ∈ Finset.univ \ T, X e
    ∀ e : ∀ i, E i,
    let A (i) := {j // j ≠ e i} → ℝ
    let μ (i) := volume.restrict {x : A i | ∀ j, 0 < x j}
    let w (i) (x : A i) := ENNReal.ofReal (∏ j, x j)
    let f (i) (x : A i) := (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
      (fun j => if h : j = e i then 1 else x ⟨j,h⟩) (Q i)) ^ 2)⁻¹
    let L (i) (t : ℝ) := ∫⁻ x in {x | ENNReal.ofReal t < w i x * f i x}, (w i x)⁻¹ ∂μ i
    (∀ r : ℕ, 0 < r →
      coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q false ^ (2*r)) =
      coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q true ^ (2*r))) →
    ∀ t : ℝ, 0 < t → L false t = L true t

-- H2 asks only whether periods distinguish different numbers of edges.
def H2 : Prop := by
  classical
  exact ∀ (n m : Bool → ℕ) (G : ∀ i, Fin (m i) → Fin (n i) × Fin (n i)),
    (∀ i, (∀ w, (Finset.univ.filter (fun e => (G i e).1 = w)).card +
      (Finset.univ.filter (fun e => (G i e).2 = w)).card = 4) ∧
      ∀ S : Finset (Fin (n i)), S.Nonempty → S ≠ Finset.univ →
        let c := (Finset.univ.filter (fun e =>
          ((G i e).1 ∈ S ∧ (G i e).2 ∉ S) ∨ ((G i e).2 ∈ S ∧ (G i e).1 ∉ S))).card
        4 ≤ c ∧ (c = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card (Fin (n i)))) →
    ∀ v : ∀ i, Fin (n i),
    let E := fun i => {e // (G i e).1 ≠ v i ∧ (G i e).2 ≠ v i}
    let V := fun i => {w // w ≠ v i}
    let g (i) (e : E i) : V i × V i :=
      (⟨(G i e.val).1,e.property.1⟩, ⟨(G i e.val).2,e.property.2⟩)
    let Q (i) : MvPolynomial (E i) ℕ := ∑ T ∈ Finset.univ.powerset.filter (fun T =>
      T.card + 1 = Nat.card (V i) ∧
      (SimpleGraph.fromRel (fun a b => ∃ e ∈ T, g i e = (a,b))).Connected),
        ∏ e ∈ Finset.univ \ T, X e
    ∀ e : ∀ i, E i,
    let L (i) := ∫⁻ x : {j // j ≠ e i} → ℝ in {x | ∀ j, 0 < x j},
      (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
        (fun j => if h : j = e i then 1 else x ⟨j,h⟩) (Q i)) ^ 2)⁻¹
    L false = L true → Nat.card (E false) = Nat.card (E true)

-- H3 asks for one squarefree coefficient in a fixed dimension.
def H3 : Prop := by
  classical
  exact ∀ (n m : Bool → ℕ) (G : ∀ i, Fin (m i) → Fin (n i) × Fin (n i)),
    (∀ i, (∀ w, (Finset.univ.filter (fun e => (G i e).1 = w)).card +
      (Finset.univ.filter (fun e => (G i e).2 = w)).card = 4) ∧
      ∀ S : Finset (Fin (n i)), S.Nonempty → S ≠ Finset.univ →
        let c := (Finset.univ.filter (fun e =>
          ((G i e).1 ∈ S ∧ (G i e).2 ∉ S) ∨ ((G i e).2 ∈ S ∧ (G i e).1 ∉ S))).card
        4 ≤ c ∧ (c = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card (Fin (n i)))) →
    ∀ v : ∀ i, Fin (n i),
    let E := fun i => {e // (G i e).1 ≠ v i ∧ (G i e).2 ≠ v i}
    let V := fun i => {w // w ≠ v i}
    let g (i) (e : E i) : V i × V i :=
      (⟨(G i e.val).1,e.property.1⟩, ⟨(G i e.val).2,e.property.2⟩)
    let Q (i) : MvPolynomial (E i) ℕ := ∑ T ∈ Finset.univ.powerset.filter (fun T =>
      T.card + 1 = Nat.card (V i) ∧
      (SimpleGraph.fromRel (fun a b => ∃ e ∈ T, g i e = (a,b))).Connected),
        ∏ e ∈ Finset.univ \ T, X e
    ∀ e : ∀ i, E i,
    let L (i) := ∫⁻ x : {j // j ≠ e i} → ℝ in {x | ∀ j, 0 < x j},
      (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
        (fun j => if h : j = e i then 1 else x ⟨j,h⟩) (Q i)) ^ 2)⁻¹
    Nat.card (E false) = Nat.card (E true) → L false = L true →
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) (Q false ^ 2) =
      coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) (Q true ^ 2)

-- H4 concerns only pairs tied on both preceding numerical tests.
-- On the finite torus count each level of the graph Laurent polynomial.
-- It suffices that polynomial representatives of the difference exist
-- whose degrees fall arbitrarily far below p - 1.  A constant offset is harmless.
def H4 : Prop := by
  classical
  exact ∀ (n m : Bool → ℕ) (G : ∀ i, Fin (m i) → Fin (n i) × Fin (n i)),
    (∀ i, (∀ w, (Finset.univ.filter (fun e => (G i e).1 = w)).card +
      (Finset.univ.filter (fun e => (G i e).2 = w)).card = 4) ∧
      ∀ S : Finset (Fin (n i)), S.Nonempty → S ≠ Finset.univ →
        let c := (Finset.univ.filter (fun e =>
          ((G i e).1 ∈ S ∧ (G i e).2 ∉ S) ∨ ((G i e).2 ∈ S ∧ (G i e).1 ∉ S))).card
        4 ≤ c ∧ (c = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card (Fin (n i)))) →
    ∀ v : ∀ i, Fin (n i),
    let E := fun i => {e // (G i e).1 ≠ v i ∧ (G i e).2 ≠ v i}
    let V := fun i => {w // w ≠ v i}
    let g (i) (e : E i) : V i × V i :=
      (⟨(G i e.val).1,e.property.1⟩, ⟨(G i e.val).2,e.property.2⟩)
    let Q (i) : MvPolynomial (E i) ℕ := ∑ T ∈ Finset.univ.powerset.filter (fun T =>
      T.card + 1 = Nat.card (V i) ∧
      (SimpleGraph.fromRel (fun a b => ∃ e ∈ T, g i e = (a,b))).Connected),
        ∏ e ∈ Finset.univ \ T, X e
    ∀ e : ∀ i, E i,
    let L (i) := ∫⁻ x : {j // j ≠ e i} → ℝ in {x | ∀ j, 0 < x j},
      (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
        (fun j => if h : j = e i then 1 else x ⟨j,h⟩) (Q i)) ^ 2)⁻¹
    Nat.card (E false) = Nat.card (E true) →
    coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) (Q false ^ 2) =
      coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) (Q true ^ 2) →
    L false = L true →
    ∀ k : ℕ, ∃ (p : ℕ) (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      let N (i) (a : ZMod p) := Nat.card {x : E i → (ZMod p)ˣ //
        eval₂ (Nat.castRingHom (ZMod p)) (fun j => ↑(x j)) (Q i) ^ 2 /
          (∏ j, (x j : ZMod p)) = a}
      ∃ P : Polynomial (ZMod p), P.natDegree + k + 1 < p ∧
        ∀ a, (N false a : ZMod p) - N true a = P.eval a

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2304_05299.main := by
  intro h1 h2 h3 h4 n₁ m₁ n₂ m₂ G₁ G₂ hg₁ hg₂ v₁ v₂ e₁ e₂
  let n := Bool.rec (motive := fun _ => ℕ) n₁ n₂
  let m := Bool.rec (motive := fun _ => ℕ) m₁ m₂
  let G := Bool.rec (motive := fun i => Fin (m i) → Fin (n i) × Fin (n i)) G₁ G₂
  have hg : (∀ i, (∀ w, (Finset.univ.filter (fun e => (G i e).1 = w)).card +
      (Finset.univ.filter (fun e => (G i e).2 = w)).card = 4) ∧
      ∀ S : Finset (Fin (n i)), S.Nonempty → S ≠ Finset.univ →
        let c := (Finset.univ.filter (fun e =>
          ((G i e).1 ∈ S ∧ (G i e).2 ∉ S) ∨ ((G i e).2 ∈ S ∧ (G i e).1 ∉ S))).card
        4 ≤ c ∧ (c = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card (Fin (n i)))) := by
    intro i
    cases i
    · exact hg₁
    · exact hg₂
  let v := Bool.rec (motive := fun i => Fin (n i)) v₁ v₂
  let E := fun i => {e // (G i e).1 ≠ v i ∧ (G i e).2 ≠ v i}
  let V := fun i => {w // w ≠ v i}
  let g (i) (e : E i) : V i × V i :=
    (⟨(G i e.val).1,e.property.1⟩, ⟨(G i e.val).2,e.property.2⟩)
  let e := Bool.rec (motive := E) e₁ e₂
  let P (i) (T : Finset (E i)) := T.card + 1 = Nat.card (V i) ∧
    (SimpleGraph.fromRel (fun a b => ∃ j ∈ T, g i j = (a,b))).Connected
  let Q (i) : MvPolynomial (E i) ℕ := ∑ T ∈ Finset.univ.powerset.filter (P i),
        ∏ j ∈ Finset.univ \ T, X j
  let D (i) (r : ℕ) := coeff (Finsupp.equivFunOnFinite.symm (fun _ => r)) (Q i ^ (2*r))
  let L (i) := ∫⁻ x : {j // j ≠ e i} → ℝ in {x | ∀ j, 0 < x j},
      (ENNReal.ofReal (eval₂ (Nat.castRingHom ℝ)
        (fun j => if h : j = e i then 1 else x ⟨j,h⟩) (Q i)) ^ 2)⁻¹
  have hc (i) (r) := partition_diagonal (g i) (P i) (fun _ => Iff.rfl) r
  have hp (i) := change_scalars (P i) (e i) inferInstance inferInstance inferInstance inferInstance
  have eq : L false = L true ↔ ∀ r, 0 < r →
      D false r * r.factorial ^ Fintype.card (E false) =
      D true r * r.factorial ^ Fintype.card (E true) := by
    constructor
    · intro hl r _
      have hs := h2 n m G hg v e hl
      have hfirst := h3 n m G hg v e hs hl
      have ht := h4 n m G hg v e hs hfirst hl
      have ha (i) (j) : degreeOf j (Q i) ≤ 1 := multiaffine _ _
      have hD : D false r = D true r :=
        diagonal_recovery _ _ (ha false) (ha true) hs ht r
      have hcard : Fintype.card (E false) = Fintype.card (E true) := by
        simpa only [Nat.card_eq_fintype_card] using hs
      rw [hD, hcard]
    · intro he
      have hD := cancel_factorials (C := D false) (D := D true) he
        (diagonal_mod (Q false)) (diagonal_mod (Q true))
      have ht := h1 n m G hg v e hD
      exact (period_layers (Q false) (e false)).trans
        ((lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t h
          exact ht t h)).trans (period_layers (Q true) (e true)).symm)
  refine Iff.trans ?_ (eq.trans ?_)
  · exact iff_of_eq (congrArg₂ Eq (hp false) (hp true))
  · refine forall_congr' fun r => forall_congr' fun _ => ?_
    exact iff_of_eq (congrArg₂ Eq (hc false r).symm (hc true r).symm)

end OMA.R_arxiv_2304_05299_R1
