import OMAStatements.S_mo_21355_c2

open MvPolynomial
namespace OMA.S_mo_21355_c2
variable {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (r : Expn n → ℕ)

private def B : Subring (Poly n) where
  carrier := {p | bounded f p}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  one_mem' := ⟨1, zero_le_one, by simp⟩
  add_mem' := by
    rintro p q ⟨a, ha, hp⟩ ⟨b, hb, hq⟩
    refine ⟨a+b, add_nonneg ha hb, fun x hx => ?_⟩
    rw [eval₂_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))
  neg_mem' := by
    rintro p ⟨a, ha, hp⟩
    refine ⟨a, ha, fun x hx => ?_⟩
    change |eval₂Hom (Int.castRingHom ℝ) x (-p)| ≤ a
    rw [map_neg, abs_neg]
    exact hp x hx
  mul_mem' := by
    rintro p q ⟨a, ha, hp⟩ ⟨b, hb, hq⟩
    refine ⟨a*b, mul_nonneg ha hb, fun x hx => ?_⟩
    rw [eval₂_mul, abs_mul]
    exact mul_le_mul (hp x hx) (hq x hx) (abs_nonneg _) ha

private lemma constants (U : Subring (Poly n)) (z : ℤ) : C z ∈ U := by
  have hz : U.subtype (z : U) = C z := by simp
  rw [← hz]
  exact (z : U).property

private lemma existsPivots : ∃ g, pivots f r g := by
  classical
  unfold pivots
  refine Classical.axiomOfChoice (β := fun _ : Expn n => Poly n)
    (r := fun e q => (candidate f r e q ∧ ∀ p, candidate f r e p →
      coeff e q ≤ coeff e p) ∨ (q = 0 ∧ ∀ p, ¬ candidate f r e p)) ?_
  intro e
  by_cases h : ∃ p, candidate f r e p
  · have ex : ∃ k : ℕ, ∃ p, candidate f r e p ∧ (coeff e p).toNat = k := by
      obtain ⟨p,hp⟩ := h
      exact ⟨_,p,hp,rfl⟩
    obtain ⟨p,hp,he⟩ := Nat.find_spec ex
    refine ⟨p, Or.inl ⟨hp, fun q hq => ?_⟩⟩
    have := Nat.find_min' ex (m := (coeff e q).toNat) ⟨q,hq,rfl⟩
    have := hq.2.2.2
    omega
  · exact ⟨0, Or.inr ⟨rfl, not_exists.mp h⟩⟩

variable {f r} {g : Expn n → Poly n}

private lemma good (hg : pivots f r g) (e : Expn n) :
    g e ∈ B f ∧ stage r (r e) (g e) := by
  rcases hg e with ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨h.2.1,h.2.2.1⟩
  · rw [h]
    exact ⟨(B f).zero_mem, by simp [stage]⟩

private lemma inside (hg : pivots f r g) (s : Set (Expn n)) :
    Subring.closure (g '' s) ≤ B f := by
  apply Subring.closure_le.mpr
  rintro _ ⟨e,_,rfl⟩
  exact (good hg e).1

private lemma reduceTop (hg : pivots f r g) (U : Subring (Poly n))
    {e : Expn n} (he : e ≠ 0) {p : Poly n} (hp : p ∈ B f)
    (hs : stage r (r e) p) (hn : coeff e p ≠ 0)
    (hw : ∃ w ∈ U, w ∈ B f ∧ stage r (r e) w ∧ coeff e w = coeff e (g e)) :
    ∃ q ∈ U, q ∈ B f ∧ stage r (r e) q ∧ coeff e q = coeff e p := by
  obtain ⟨w,hu,hb,ht,hw⟩ := hw
  rcases hg e with ⟨hc,hmin⟩ | ⟨_,hno⟩
  · have hpos : 0 < coeff e w := hw.symm ▸ hc.2.2.2
    let z := coeff e p / coeff e w
    refine ⟨C z * w, U.mul_mem (constants U z) hu,
      (B f).mul_mem (constants _ z) hb, ?_, ?_⟩
    · intro d hd h
      rw [coeff_C_mul, ht d hd h, mul_zero]
    have eq : coeff e (p - C z * w) = coeff e p % coeff e w := by
      rw [coeff_sub, coeff_C_mul, mul_comm, Int.emod_def]
    by_contra hne
    have hc' : candidate f r e (p - C z * w) := by
      refine ⟨he, (B f).sub_mem hp ((B f).mul_mem (constants _ z) hb), ?_, ?_⟩
      · intro d hd h
        rw [coeff_sub, coeff_C_mul, ht d hd h, hs d hd h, mul_zero, sub_zero]
      · have h0 := Int.emod_nonneg (coeff e p) hpos.ne'
        rw [coeff_sub] at eq
        rw [coeff_sub]
        omega
    have h := hmin _ hc'
    rw [← hw, eq] at h
    exact (Int.emod_lt_of_pos _ hpos).not_ge h
  · rcases lt_or_gt_of_ne hn with h | h
    · exact (hno (-p) ⟨he, (B f).neg_mem hp, fun d hd h' => by
        rw [coeff_neg, hs d hd h', neg_zero], by rw [coeff_neg]; omega⟩).elim
    · exact (hno p ⟨he,hp,hs,h⟩).elim

private lemma generate (hr : Function.Injective r) (hg : pivots f r g) :
    B f ≤ Subring.closure (g '' jumps r g) := by
  classical
  let U := Subring.closure (g '' jumps r g)
  have aux (k : ℕ) (p : Poly n) (hp : p ∈ B f)
      (hs : ∀ e, e ≠ 0 → k ≤ r e → coeff e p = 0) : p ∈ U := by
    induction k generalizing p with
    | zero =>
      have eq : p = C (coeff 0 p) := by
        apply MvPolynomial.ext
        intro e
        by_cases h : e = 0
        · rw [h, coeff_C, if_pos rfl]
        · rw [coeff_C, if_neg (Ne.symm h), hs e h (Nat.zero_le _)]
      rw [eq]
      exact constants _ _
    | succ k ih =>
      by_cases hx : ∃ e, e ≠ 0 ∧ r e = k ∧ coeff e p ≠ 0
      · obtain ⟨e,he,hk,hn⟩ := hx
        have sp : stage r (r e) p := fun d hd h => hs d hd (by omega)
        have hw : ∃ w ∈ U, w ∈ B f ∧ stage r (r e) w ∧ coeff e w = coeff e (g e) := by
          by_cases hj : e ∈ jumps r g
          · exact ⟨g e, Subring.subset_closure (Set.mem_image_of_mem g hj),
              (good hg e).1, (good hg e).2, rfl⟩
          · obtain ⟨w,hw,sw,ew⟩ := not_not.mp (show ¬ ¬ ∃ w ∈
                Subring.closure (g '' {d | r d < r e}), stage r (r e) w ∧
                  coeff e w = coeff e (g e) from hj)
            have sub : Subring.closure (g '' {d | r d < r e}) ≤ U := by
              apply Subring.closure_le.mpr
              rintro _ ⟨d,hd,rfl⟩
              change r d < r e at hd
              exact ih _ (good hg d).1 (fun a ha h => (good hg d).2 a ha (by omega))
            exact ⟨w,sub hw,inside hg _ hw,sw,ew⟩
        obtain ⟨q,hq,bq,sq,eq⟩ := reduceTop hg U he hp sp hn hw
        have hm : p - q ∈ U := by
          apply ih _ ((B f).sub_mem hp bq)
          intro d hd h
          rw [coeff_sub]
          rcases h.eq_or_lt with h' | h'
          · rw [hr (h'.symm.trans hk.symm),eq,sub_self]
          · rw [hs d hd h', sq d hd (by omega),sub_zero]
        exact (sub_add_cancel p q) ▸ U.add_mem hm hq
      · apply ih _ hp
        intro e he h
        rcases h.eq_or_lt with h' | h'
        · exact by_contra fun hn => hx ⟨e,he,h'.symm,hn⟩
        · exact hs e he h'
  intro p hp
  obtain ⟨k,hk⟩ := (p.support.image r).exists_le
  apply aux (k+1) p hp
  intro e _ h
  by_contra hn
  exact (Nat.not_succ_le_self k) (h.trans (hk _ (Finset.mem_image_of_mem r
    (mem_support_iff.mpr hn))))

private lemma finiteJumps (hr : Function.Injective r) (hg : pivots f r g)
    (t : Finset (Poly n)) (ht : Subring.closure (t : Set (Poly n)) = B f) :
    (jumps r g).Finite := by
  classical
  let A := fun k : ℕ => Subring.closure (g '' {d | r d < k})
  have mono : Monotone A := by
    intro i j h
    exact Subring.closure_mono (Set.image_mono (fun _ hd => lt_of_lt_of_le hd h))
  have hu : B f ≤ ⨆ k, A k := by
    apply (generate hr hg).trans
    apply Subring.closure_le.mpr
    rintro _ ⟨d,_,rfl⟩
    exact (le_iSup A (r d + 1) : A (r d + 1) ≤ _) (Subring.subset_closure
      ⟨d,Nat.lt_succ_self _,rfl⟩)
  have hx (p : ↥t) : ∃ k, p.val ∈ A k := by
    apply (Subring.mem_iSup_of_directed mono.directed_le).mp
    apply hu
    rw [← ht]
    exact Subring.subset_closure p.property
  choose k hk using hx
  obtain ⟨m,hm⟩ := (Set.finite_range k).exists_le
  have sub : B f ≤ A m := by
    rw [← ht]
    apply Subring.closure_le.mpr
    intro p hp
    let a : ↥t := ⟨p,hp⟩
    exact mono (hm _ (Set.mem_range_self a)) (hk a)
  apply Set.Finite.of_finite_image (f := r) _ hr.injOn
  apply (Set.finite_Iic m).subset
  rintro _ ⟨e,he,rfl⟩
  by_contra h
  change ¬ r e ≤ m at h
  exact he ⟨g e, mono (le_of_not_ge h) (sub (good hg e).1), (good hg e).2, rfl⟩

private lemma denseCase (hd : denseIntegralPoints f) :
    {p | bounded f p} = Set.range (C : ℤ →+* Poly n) := by
  apply Set.Subset.antisymm
  · rintro p ⟨M,_,hp⟩
    obtain ⟨m,hm⟩ := exists_nat_gt M
    have hprod : (∏ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (p - C z)) = 0 := by
      apply hd
      intro x hx
      have ev : (Int.castRingHom ℝ).comp (eval x) =
          eval₂Hom (Int.castRingHom ℝ) (fun i => (x i : ℝ)) := by
        ext <;> simp
      have he : (eval x p : ℝ) =
          eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) p :=
        DFunLike.congr_fun ev p
      have hle : |eval x p| ≤ (m : ℤ) := by
        have hreal : |(eval x p : ℝ)| ≤ (m : ℝ) := by
          rw [he]
          exact (hp _ hx).trans hm.le
        exact_mod_cast hreal
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_Icc.mpr (abs_le.mp hle))
      rw [map_sub,eval_C,sub_self]
    obtain ⟨z,_,hz⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨z,(sub_eq_zero.mp hz).symm⟩
  · rintro _ ⟨z,rfl⟩
    exact constants (B f) z

end OMA.S_mo_21355_c2
open OMA.S_mo_21355_c2

theorem OMA.solution : type_of% @OMA.S_mo_21355_c2.main := by
  intro N F R hR
  refine ⟨denseCase, existsPivots F R, ⟨?_,?_⟩, ?_⟩
  · intro h e p hp
    have hm : p ∈ Set.range (C : ℤ →+* Poly N) := h ▸
      (show p ∈ {p | bounded F p} from hp.2.1)
    obtain ⟨z,rfl⟩ := hm
    have hh := hp.2.2.2
    rw [coeff_C, if_neg (Ne.symm hp.1)] at hh
    exact lt_irrefl _ hh
  · intro h
    obtain ⟨g,hg⟩ := existsPivots F R
    apply Set.Subset.antisymm
    · have sub : Subring.closure (g '' jumps R g) ≤ (C : ℤ →+* Poly N).range := by
        apply Subring.closure_le.mpr
        rintro _ ⟨e,_,rfl⟩
        rcases hg e with ⟨hc,_⟩ | ⟨hz,_⟩
        · exact (h e _ hc).elim
        · rw [hz]
          exact Subring.zero_mem _
      exact fun _ hp => sub (generate hR hg hp)
    · rintro _ ⟨z,rfl⟩
      exact constants (B F) z
  · intro g hg
    have eq : Subring.closure (g '' jumps R g) = B F :=
      le_antisymm (inside hg _) (generate hR hg)
    refine ⟨congrArg SetLike.coe eq, ⟨?_,?_⟩⟩
    · rintro ⟨t,ht⟩
      exact finiteJumps hR hg t (SetLike.coe_injective ht)
    · intro h
      refine ⟨(h.image g).toFinset, ?_⟩
      rw [Set.Finite.coe_toFinset, eq]
      rfl
