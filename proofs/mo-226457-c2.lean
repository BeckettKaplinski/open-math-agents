import OMAStatements.S_mo_226457_c2

open Polynomial OMA.S_mo_226457_c2

private theorem fractions {R L : Type} [CommRing R] [Field L] (u : R →+* L) :
    ∃ (K : Type) (_ : Field K) (ι : R →+* K) (j : K →+* L),
      (∀ a, j (ι a) = u a) ∧ ∀ z : K, ∃ a b : R, ι b ≠ 0 ∧ z * ι b = ι a := by
  let K := FractionRing u.range
  let i := algebraMap u.range K
  let j : K →+* L := IsFractionRing.lift (g := u.range.subtype) Subtype.val_injective
  refine ⟨K, inferInstance, i.comp u.rangeRestrict, j, ?_, ?_⟩
  · intro a
    exact IsFractionRing.lift_algebraMap (g := u.range.subtype) Subtype.val_injective
      (u.rangeRestrict a)
  · intro z
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective u.range z
    obtain ⟨a, rfl⟩ := u.rangeRestrict_surjective x
    obtain ⟨b, rfl⟩ := u.rangeRestrict_surjective y
    have hb : i (u.rangeRestrict b) ≠ 0 :=
      (map_ne_zero_iff i (IsFractionRing.injective u.range K)).mpr (nonZeroDivisors.ne_zero hy)
    exact ⟨a, b, hb, (eq_div_iff hb).mp hxy.symm⟩

private theorem factorKer {K L : Type} [Field K] [Field L] (v : K[X] →+* L)
    (hv : Function.Surjective v) :
    ∃ h : K[X], Irreducible h ∧ ∀ p, v p = 0 ↔ h ∣ p := by
  obtain ⟨h, hh⟩ := Submodule.IsPrincipal.principal (RingHom.ker v)
  change RingHom.ker v = Ideal.span {h} at hh
  have mem (p : K[X]) : v p = 0 ↔ h ∣ p := by
    rw [← RingHom.mem_ker, hh, Ideal.mem_span_singleton]
  have hn : h ≠ 0 := by
    intro he
    obtain ⟨q, hq⟩ := hv ((v X)⁻¹)
    by_cases hx : v X = 0
    · have t := (mem X).mp hx
      simp [he] at t
    · have t := (mem (X * q - 1)).mp (by rw [map_sub, map_mul, hq, mul_inv_cancel₀ hx,
          map_one, sub_self])
      rw [he, zero_dvd_iff] at t
      have := congrArg (eval (0 : K)) t
      simp at this
  have hp : (Ideal.span {h}).IsPrime := hh ▸ (RingHom.ker_isMaximal_of_surjective v hv).isPrime
  exact ⟨h, ((Ideal.span_singleton_prime hn).mp hp).irreducible, mem⟩

private theorem classify {R : Type} [CommRing R] (f : R[X]) (M : Ideal R[X]) :
    (M.IsMaximal ∧ f ∈ M) ↔
      ∃ (K : Type) (_ : Field K) (ι : R →+* K) (h : K[X]),
        FactorData f ι h ∧ ∀ g : R[X], g ∈ M ↔ h ∣ g.map ι := by
  constructor
  · rintro ⟨hm, hf⟩
    let _ := Ideal.Quotient.field M
    let q := Ideal.Quotient.mk M
    obtain ⟨K, k, ι, j, hj, frac⟩ := fractions (q.comp C)
    let v := eval₂RingHom j (q X)
    have eq : v.comp (mapRingHom ι) = q := by
      apply Polynomial.ringHom_ext
      · intro a
        change eval₂ j (q X) ((C a).map ι) = q (C a)
        rw [map_C, eval₂_C]
        exact hj a
      · change eval₂ j (q X) (X.map ι) = q X
        rw [map_X, eval₂_X]
    have ev (g : R[X]) : v (g.map ι) = q g := DFunLike.congr_fun eq g
    have sv : Function.Surjective v := by
      intro z
      obtain ⟨p, hp⟩ := (Ideal.Quotient.mk_surjective (I := M)) z
      exact ⟨p.map ι, (ev p).trans hp⟩
    obtain ⟨h, ih, dh⟩ := factorKer v sv
    have mem (g : R[X]) : g ∈ M ↔ h ∣ g.map ι := by
      rw [← dh, ev]
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    refine ⟨K, k, ι, h, ⟨frac, ih, (mem f).mp hf, ?_⟩, mem⟩
    intro b hb
    obtain ⟨p, hp⟩ := (Ideal.Quotient.mk_surjective (I := M)) ((j (ι b))⁻¹)
    refine ⟨p, (dh _).mp ?_⟩
    have vc : v (C (ι b)) = j (ι b) := eval₂_C _ _
    rw [map_sub, map_mul, vc, ev, show q p = _ from hp, mul_inv_cancel₀
      ((map_ne_zero_iff j j.injective).mpr hb), map_one, sub_self]
  · rintro ⟨K, k, ι, h, ⟨frac, ih, hf, inv⟩, mem⟩
    let _ : Fact (Irreducible h) := ⟨ih⟩
    let v := AdjoinRoot.mk h
    let w := v.comp (mapRingHom ι)
    have eq : M = RingHom.ker w := by
      ext g
      exact (mem g).trans AdjoinRoot.mk_eq_zero.symm
    refine ⟨?_, (mem f).mpr hf⟩
    rw [eq]
    apply RingHom.ker_isMaximal_of_surjective
    intro z
    obtain ⟨p, rfl⟩ := (AdjoinRoot.mk_surjective (g := h)) z
    change ∃ g : R[X], v (g.map ι) = v p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [Polynomial.map_add, map_add, ha, hb, map_add]⟩
    | monomial n x =>
      obtain ⟨a, b, hb, hx⟩ := frac x
      obtain ⟨r, hr⟩ := inv b hb
      have e : v (C (ι b) * r.map ι - 1) = 0 := AdjoinRoot.mk_eq_zero.mpr hr
      rw [map_sub, map_one, sub_eq_zero] at e
      refine ⟨C a * r * X ^ n, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
        ← C_mul_X_pow_eq_monomial, ← hx, map_mul C, mul_assoc (C x) (C (ι b)) (r.map ι), map_mul v,
        map_mul v, e, mul_one, map_mul v]

theorem OMA.solution : type_of% @OMA.S_mo_226457_c2.main := by
  intro R _ f
  refine ⟨classify f, ?_⟩
  intro g
  constructor
  · intro all K k ι h data
    let M := RingHom.ker ((AdjoinRoot.mk h).comp (mapRingHom ι))
    have mem (p : R[X]) : p ∈ M ↔ h ∣ p.map ι := AdjoinRoot.mk_eq_zero
    obtain ⟨hm, hf⟩ := (classify f M).mpr ⟨K, k, ι, h, data, mem⟩
    exact (mem g).mp (all M hm hf)
  · intro all M hm hf
    obtain ⟨K, k, ι, h, data, mem⟩ := (classify f M).mp ⟨hm, hf⟩
    exact (mem g).mpr (all K ι h data)
