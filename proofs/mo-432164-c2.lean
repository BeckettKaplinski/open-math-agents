import OMAStatements.S_mo_432164_c2

open Polynomial OMA.S_mo_432164_c2

namespace OMA.S_mo_432164_c2.Proof

/-! ### Part 1: General reduction bounds -/

private lemma castHom_dvd_comp_eval₂ (P : ℤ[X]) {m k : ℕ} [NeZero m] [NeZero k] (h : m ∣ k)
    (x : ZMod k) :
    ZMod.castHom h (ZMod m) (P.eval₂ (Int.castRingHom (ZMod k)) x) =
      P.eval₂ (Int.castRingHom (ZMod m)) (ZMod.castHom h (ZMod m) x) := by
  have heq : (ZMod.castHom h (ZMod m)).comp (Int.castRingHom (ZMod k)) =
      Int.castRingHom (ZMod m) := RingHom.ext_int _ _
  rw [Polynomial.hom_eval₂, heq]

private lemma image_castHom_imageSet (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] :
    (imageSet P (m * p)).image (ZMod.castHom (dvd_mul_right m p) (ZMod m)) = imageSet P m := by
  ext y
  simp only [Finset.mem_image, imageSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨ZMod.castHom (dvd_mul_right m p) (ZMod m) x, (castHom_dvd_comp_eval₂ P _ x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := ZMod.castHom_surjective (dvd_mul_right m p) x
    exact ⟨P.eval₂ (Int.castRingHom (ZMod (m * p))) x', ⟨x', rfl⟩,
      by rw [castHom_dvd_comp_eval₂ P, hx']⟩

private lemma card_fiber_castHom_mul (m p : ℕ) [NeZero m] [NeZero p] (y : ZMod m) :
    (Finset.univ.filter fun z : ZMod (m * p) =>
      ZMod.castHom (dvd_mul_right m p) (ZMod m) z = y).card = p := by
  let f : Fin p → ZMod (m * p) := fun t => ((y.val + t.val * m : ℕ) : ZMod (m * p))
  have hm : 0 < m := NeZero.pos m
  have hp : 0 < p := NeZero.pos p
  have hcard : (Finset.univ.image f).card = p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have ha : y.val + a.val * m < m * p := by
        have := y.val_lt; have := a.isLt; nlinarith
      have hb : y.val + b.val * m < m * p := by
        have := y.val_lt; have := b.isLt; nlinarith
      have heq : y.val + a.val * m = y.val + b.val * m := by
        have hval := congrArg ZMod.val hab
        dsimp [f] at hval
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel heq))
  have hset : (Finset.univ.filter fun z : ZMod (m * p) =>
      ZMod.castHom (dvd_mul_right m p) (ZMod m) z = y) = Finset.univ.image f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      have hmod : z.val % m = y.val := by
        have := congrArg ZMod.val hz
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at this
        exact this
      have hq : z.val / m < p := by
        have hlt : z.val < m * p := z.val_lt
        exact (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
      refine ⟨⟨z.val / m, hq⟩, ?_⟩
      dsimp [f]
      have hdiv : y.val + z.val / m * m = z.val := by
        have h1 := Nat.div_add_mod z.val m
        rw [hmod] at h1; linarith
      rw [hdiv, ZMod.natCast_zmod_val]
    · rintro ⟨t, rfl⟩
      change ZMod.castHom (dvd_mul_right m p) (ZMod m) ((y.val + t.val * m : ℕ) : ZMod (m * p)) = y
      rw [map_natCast]
      have hme : (y.val + t.val * m : ℕ) ≡ y.val [MOD m] := by rw [Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt]
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hme, ZMod.natCast_zmod_val]
  rw [hset, hcard]

private lemma part1 (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] :
    (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
    (imageSet P (m * p)).card ≤ p * (imageSet P m).card := by
  have himg := image_castHom_imageSet P m p
  constructor
  · rw [← himg]; exact Finset.card_image_le
  · have hsub : imageSet P (m * p) ⊆
        (imageSet P m).biUnion fun y =>
          Finset.univ.filter fun z : ZMod (m * p) =>
            ZMod.castHom (dvd_mul_right m p) (ZMod m) z = y := by
      intro z hz
      rw [Finset.mem_biUnion]
      refine ⟨ZMod.castHom (dvd_mul_right m p) (ZMod m) z, ?_, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
      rw [← himg]; exact Finset.mem_image_of_mem _ hz
    calc (imageSet P (m * p)).card
        ≤ ((imageSet P m).biUnion fun y =>
            Finset.univ.filter fun z : ZMod (m * p) =>
              ZMod.castHom (dvd_mul_right m p) (ZMod m) z = y).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ imageSet P m,
            (Finset.univ.filter fun z : ZMod (m * p) =>
              ZMod.castHom (dvd_mul_right m p) (ZMod m) z = y).card := Finset.card_biUnion_le
      _ = ∑ _y ∈ imageSet P m, p := by
          refine Finset.sum_congr rfl fun y _ => card_fiber_castHom_mul m p y
      _ = p * (imageSet P m).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 2: General Hensel unit-image scaling -/

private lemma eval₂_add_sq_zero {R : Type*} [CommRing R] (P : ℤ[X]) (x h : R) (hh : h * h = 0) :
    P.eval₂ (Int.castRingHom R) (x + h) =
      P.eval₂ (Int.castRingHom R) x + h * P.derivative.eval₂ (Int.castRingHom R) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, derivative_add, hp, hq]
    ring
  | monomial d a =>
    simp only [eval₂_monomial, derivative_monomial]
    have hpow : ∀ k : ℕ, (x + h) ^ k = x ^ k + (k : R) * x ^ (k - 1) * h := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k =>
          calc (x + h) ^ (k + 2)
              = (x + h) ^ (k + 1) * (x + h) := pow_succ _ _
            _ = (x ^ (k + 1) + ((k + 1 : ℕ) : R) * x ^ k * h) * (x + h) := by simpa using congrArg (· * (x + h)) ih
            _ = x ^ (k + 2) + ((k + 2 : ℕ) : R) * x ^ (k + 1) * h +
                  ((k + 1 : ℕ) : R) * x ^ k * (h * h) := by push_cast; ring
            _ = x ^ (k + 2) + ((k + 2 : ℕ) : R) * x ^ (k + 1) * h := by rw [hh]; ring
    rw [hpow d]
    simp only [map_mul, map_natCast]
    ring

private lemma coprime_pow_iff {p n : ℕ} (_hp : p.Prime) (hn : 1 ≤ n) (z : ZMod (p ^ n))
    [NeZero (p ^ n)] :
    z.val.Coprime p ↔ IsUnit z := by
  have h1 : z.val.Coprime p ↔ z.val.Coprime (p ^ n) :=
    (Nat.coprime_pow_right_iff (by omega) z.val p).symm
  rw [h1]; have hu := ZMod.isUnit_iff_coprime z.val (p ^ n); rw [ZMod.natCast_zmod_val] at hu; exact hu.symm

private lemma val_coprime_castHom {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    [NeZero (p ^ n)] [NeZero (p ^ (n + 1))] (z : ZMod (p ^ (n + 1))) :
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) z).val.Coprime p ↔
      z.val.Coprime p := by
  have hd : p ∣ p ^ n := dvd_pow_self p (by omega)
  have hmod : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) z).val % p =
      z.val % p := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd]
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

private lemma part2 (P : ℤ[X]) (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    [NeZero p] [NeZero (p ^ n)] [NeZero (p ^ (n + 1))]
    (hns : ∀ x : ZMod p,
      P.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0 →
      P.derivative.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0) :
    unitsInImage P p (n + 1) = p * unitsInImage P p n ∧
    unitsInImage P p n ∣ unitsInImage P p (n + 1) := by
  have hdvd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hEq : (imageSet P (p ^ (n + 1))).filter (fun y => y.val.Coprime p) =
      ((imageSet P (p ^ n)).filter (fun y => y.val.Coprime p)).biUnion fun y =>
        Finset.univ.filter fun z : ZMod (p ^ (n + 1)) =>
          ZMod.castHom hdvd (ZMod (p ^ n)) z = y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hc⟩
      refine ⟨ZMod.castHom hdvd (ZMod (p ^ n)) z, ⟨?_, (val_coprime_castHom hp hn z).mpr hc⟩, rfl⟩
      simp only [imageSet, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨x, rfl⟩ := hz
      exact ⟨ZMod.castHom hdvd (ZMod (p ^ n)) x, (castHom_dvd_comp_eval₂ P hdvd x).symm⟩
    · rintro ⟨y, ⟨hy, hcy⟩, hzy⟩
      have hcz : z.val.Coprime p := (val_coprime_castHom hp hn z).mp (by rwa [hzy])
      refine ⟨?_, hcz⟩
      simp only [imageSet, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨x0, hx0⟩ := hy
      obtain ⟨x, hx⟩ := ZMod.castHom_surjective hdvd x0
      have hpx_eq : ZMod.castHom hdvd (ZMod (p ^ n)) (P.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x) =
          ZMod.castHom hdvd (ZMod (p ^ n)) z := by
        rw [castHom_dvd_comp_eval₂ P hdvd, hx, hx0, hzy]
      have hdiff_zero : ZMod.castHom hdvd (ZMod (p ^ n))
          (z - P.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x) = 0 := by
        rw [map_sub, hpx_eq, sub_self]
      have hpndvd : p ^ n ∣ (z - P.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x).val := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hdiff_zero
        exact hdiff_zero
      obtain ⟨r, hr⟩ := hpndvd
      have hdiff : z - P.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x =
          (p ^ n : ZMod (p ^ (n + 1))) * (r : ZMod (p ^ (n + 1))) := by
        have := congrArg (Nat.cast (R := ZMod (p ^ (n + 1)))) hr
        simpa [ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_pow] using this
      -- Show P'(x) is nonzero mod p
      have hdvd1 : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      have hdvdn : p ∣ p ^ n := dvd_pow_self p (by omega)
      have hP_mod_p : P.eval₂ (Int.castRingHom (ZMod p)) (ZMod.castHom hdvd1 (ZMod p) x) ≠ 0 := by
        rw [← castHom_dvd_comp_eval₂ P hdvd1 x]
        intro h0
        have h1 : ZMod.castHom hdvdn (ZMod p)
            (ZMod.castHom hdvd (ZMod (p ^ n)) (P.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x)) = 0 := by
          have hcomp : (ZMod.castHom hdvdn (ZMod p)).comp (ZMod.castHom hdvd (ZMod (p ^ n))) =
              ZMod.castHom hdvd1 (ZMod p) := by ext; simp
          rw [← RingHom.comp_apply, hcomp]
          simpa using h0
        rw [hpx_eq, hzy] at h1
        have hpd : p ∣ y.val := by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h1
          exact h1
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcy.symm hpd
      have hP'_mod_p : P.derivative.eval₂ (Int.castRingHom (ZMod p))
          (ZMod.castHom hdvd1 (ZMod p) x) ≠ 0 := hns _ hP_mod_p
      have : Fact p.Prime := ⟨hp⟩
      let d_p : ZMod p := P.derivative.eval₂ (Int.castRingHom (ZMod p)) (ZMod.castHom hdvd1 (ZMod p) x)
      let t_p : ZMod p := (r : ZMod p) * d_p⁻¹
      have htp_eq : t_p * d_p = (r : ZMod p) := by
        dsimp [t_p]; rw [mul_assoc, inv_mul_cancel₀ hP'_mod_p, mul_one]
      let t : ℕ := t_p.val
      -- Simply prove p^n * (t * P'(x)) = p^n * r in ZMod (p^(n+1))!
      have hmul_eq : (p ^ n : ZMod (p ^ (n + 1))) *
          ((t : ZMod (p ^ (n + 1))) * P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x) =
          (p ^ n : ZMod (p ^ (n + 1))) * (r : ZMod (p ^ (n + 1))) := by
        have hdiff_p : ((t : ZMod p) *
            ZMod.castHom hdvd1 (ZMod p) (P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x) -
            (r : ZMod p)) = 0 := by
          rw [castHom_dvd_comp_eval₂ P.derivative hdvd1 x]
          dsimp [t]; rw [ZMod.natCast_zmod_val]
          exact sub_eq_zero.mpr htp_eq
        have hp_dvd_val : p ∣ ((t : ZMod (p ^ (n + 1))) *
            P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x - (r : ZMod (p ^ (n + 1)))).val := by
          rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, show ∀ a : ZMod (p ^ (n + 1)), ZMod.cast a = ZMod.castHom hdvd1 (ZMod p) a from fun a => (ZMod.castHom_apply a).symm]
          simpa [map_sub, map_mul, map_natCast] using hdiff_p
        obtain ⟨q, hq⟩ := hp_dvd_val
        have hval_eq : (t : ZMod (p ^ (n + 1))) *
            P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x - (r : ZMod (p ^ (n + 1))) =
            (p : ZMod (p ^ (n + 1))) * (q : ZMod (p ^ (n + 1))) := by
          have := congrArg (Nat.cast (R := ZMod (p ^ (n + 1)))) hq
          simpa [ZMod.natCast_zmod_val, Nat.cast_mul] using this
        have hzero : (p ^ n : ZMod (p ^ (n + 1))) * (p : ZMod (p ^ (n + 1))) = 0 := by
          rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        calc (p ^ n : ZMod (p ^ (n + 1))) *
              ((t : ZMod (p ^ (n + 1))) * P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x)
            = (p ^ n : ZMod (p ^ (n + 1))) * (r : ZMod (p ^ (n + 1))) +
              (p ^ n : ZMod (p ^ (n + 1))) *
                ((t : ZMod (p ^ (n + 1))) *
                  P.derivative.eval₂ (Int.castRingHom (ZMod (p ^ (n + 1)))) x - (r : ZMod (p ^ (n + 1)))) := by ring
          _ = (p ^ n : ZMod (p ^ (n + 1))) * (r : ZMod (p ^ (n + 1))) +
              ((p ^ n : ZMod (p ^ (n + 1))) * (p : ZMod (p ^ (n + 1)))) * (q : ZMod (p ^ (n + 1))) := by
              rw [hval_eq]; ring
          _ = (p ^ n : ZMod (p ^ (n + 1))) * (r : ZMod (p ^ (n + 1))) := by rw [hzero, zero_mul, add_zero]
      have hsq : ((p ^ n : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1)))) *
          ((p ^ n : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1)))) = 0 := by
        have h2n : p ^ (n + 1) ∣ p ^ (2 * n) := pow_dvd_pow p (by omega)
        have hpow0 : ((p ^ n : ZMod (p ^ (n + 1))) * (p ^ n : ZMod (p ^ (n + 1)))) = 0 := by
          rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← two_mul]
          exact h2n
        calc ((p ^ n : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1)))) *
              ((p ^ n : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1))))
            = ((p ^ n : ZMod (p ^ (n + 1))) * (p ^ n : ZMod (p ^ (n + 1)))) *
              ((t : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1)))) := by ring
          _ = 0 := by rw [hpow0, zero_mul]
      refine ⟨x + (p ^ n : ZMod (p ^ (n + 1))) * (t : ZMod (p ^ (n + 1))), ?_⟩
      rw [eval₂_add_sq_zero P x _ hsq, mul_assoc, hmul_eq, ← hdiff]
      ring
  have hmul : unitsInImage P p (n + 1) = p * unitsInImage P p n := by
    unfold unitsInImage
    rw [hEq, Finset.card_biUnion]
    · have hfib : ∀ y ∈ (imageSet P (p ^ n)).filter (fun y => y.val.Coprime p),
          (Finset.univ.filter fun z : ZMod (p ^ (n + 1)) =>
            ZMod.castHom hdvd (ZMod (p ^ n)) z = y).card = p := by
        intro y _
        have heq_mul : p ^ (n + 1) = p ^ n * p := pow_succ p n
        let e : ZMod (p ^ (n + 1)) ≃+* ZMod (p ^ n * p) := ZMod.ringEquivCongr heq_mul
        have hcomp : ∀ z : ZMod (p ^ (n + 1)),
            ZMod.castHom (dvd_mul_right (p ^ n) p) (ZMod (p ^ n)) (e z) =
              ZMod.castHom hdvd (ZMod (p ^ n)) z := by
          intro z
          rw [← ZMod.natCast_zmod_val z]
          simp only [map_natCast]
        have hbij : (Finset.univ.filter fun z : ZMod (p ^ (n + 1)) =>
            ZMod.castHom hdvd (ZMod (p ^ n)) z = y).card =
            (Finset.univ.filter fun z : ZMod (p ^ n * p) =>
              ZMod.castHom (dvd_mul_right (p ^ n) p) (ZMod (p ^ n)) z = y).card := by
          refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
          · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; rwa [hcomp]
          · intro a _ b _ hab; exact e.injective hab
          · intro w hw
            refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            rwa [← hcomp (e.symm w), e.apply_symm_apply]
        rw [hbij, card_fiber_castHom_mul (p ^ n) p y]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  exact ⟨hmul, ⟨p, by rw [hmul, mul_comm]⟩⟩

/-! ### Parts 3–5: Exact formulas and universal divisibility for `X ^ k` -/

private lemma unitsInImage_X_pow_eq_card_pow_image (p k n : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hn : 1 ≤ n) [NeZero (p ^ n)] :
    unitsInImage (X ^ k) p n =
      (Finset.univ.image fun u : (ZMod (p ^ n))ˣ => u ^ k).card := by
  unfold unitsInImage imageSet
  refine Finset.card_bij
    (fun y hy => (coprime_pow_iff hp hn y).mp (Finset.mem_filter.mp hy).2 |>.unit)
    ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨⟨x, hx⟩, hcy⟩ := hy
    have hxk : (X ^ k : ℤ[X]).eval₂ (Int.castRingHom (ZMod (p ^ n))) x = x ^ k := by simp
    rw [hxk] at hx
    have hx_unit : IsUnit x := by
      have : IsUnit (x ^ k) := by rw [hx]; exact (coprime_pow_iff hp hn y).mp hcy
      have hpow : x ^ k = x * x ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hpow] at this
      exact isUnit_of_mul_isUnit_left this
    refine ⟨hx_unit.unit, ?_⟩
    apply Units.ext
    simpa [hx_unit.unit_spec] using hx
  · intro a ha b hb hab
    have h := congrArg (fun u : (ZMod (p ^ n))ˣ => (u : ZMod (p ^ n))) hab
    simpa using h
  · intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨u, rfl⟩ := hv
    refine ⟨((u ^ k : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨(u : ZMod (p ^ n)), by simp⟩, (coprime_pow_iff hp hn _).mpr (u ^ k).isUnit⟩

private lemma card_image_pow_cyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidableEq G] (k : ℕ) :
    (Finset.univ.image fun u : G => u ^ k).card =
      Fintype.card G / Nat.gcd k (Fintype.card G) := by
  let f : G →* G := powMonoidHom k
  have hrange : (Finset.univ.image fun u : G => u ^ k).card = Nat.card f.range := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.image fun u : G => u ^ k)]
    intro x; simp [f, powMonoidHom_apply]
  rw [hrange]
  have hcard_mul := Subgroup.card_mul_index f.ker
  have hker_eq : Nat.card f.range = f.ker.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic G›
  have hord : orderOf (g ^ k) = Fintype.card G / Nat.gcd k (Fintype.card G) := by
    rw [orderOf_pow, hg, Nat.card_eq_fintype_card, Nat.gcd_comm]
  have hrange_eq : f.range = Subgroup.zpowers (g ^ k) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have htop : Subgroup.zpowers g = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
      have hu : u ∈ Subgroup.zpowers g := by rw [htop]; trivial
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, by
        simp [f, powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
    · intro hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨g ^ m, ?_⟩
      simp [f, powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hrange_eq, Nat.card_zpowers, hord]

private lemma part3 (p k n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hn : 1 ≤ n)
    [NeZero (p ^ n)] :
    unitsInImage (X ^ k) p n =
      ((p - 1) * p ^ (n - 1)) / Nat.gcd k ((p - 1) * p ^ (n - 1)) := by
  have : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  rw [unitsInImage_X_pow_eq_card_pow_image p k n hp hk hn, card_image_pow_cyclic k]
  have hphi : Fintype.card (ZMod (p ^ n))ˣ = (p - 1) * p ^ (n - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega), mul_comm]
  rw [hphi]

/-! ### Part 4: `p = 2` structure of `(ZMod (2 ^ n))ˣ` -/

private lemma five_pow_two_pow_mod (m : ℕ) :
    (5 : ℕ) ^ (2 ^ m) % (2 ^ (m + 3)) = 1 + 2 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 5 ^ (2 ^ m) = 2 ^ (m + 3) * (5 ^ (2 ^ m) / 2 ^ (m + 3)) + (1 + 2 ^ (m + 2)) := by
      have := Nat.div_add_mod (5 ^ (2 ^ m)) (2 ^ (m + 3)); omega
    set q := 5 ^ (2 ^ m) / 2 ^ (m + 3)
    have hsq : 5 ^ (2 ^ (m + 1)) = (5 ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hsq, h1]
    have hexp : (2 ^ (m + 3) * q + (1 + 2 ^ (m + 2))) ^ 2 =
        (1 + 2 ^ (m + 3)) + 2 ^ (m + 4) * (q + 2 ^ m + 2 ^ (m + 2) * q ^ 2 + 2 ^ (m + 2) * q) := by
      have ha : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
      have hb : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by rw [pow_succ, ha]; ring
      have hc : 2 ^ (m + 2) * 2 ^ (m + 2) = 2 ^ (m + 4) * 2 ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hd : 2 ^ (m + 3) * 2 ^ (m + 3) = 2 ^ (m + 4) * 2 ^ (m + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have he : 2 * (2 ^ (m + 3) * 2 ^ (m + 2)) = 2 ^ (m + 4) * 2 ^ (m + 2) := by
        rw [show 2 * (2 ^ (m + 3) * 2 ^ (m + 2)) = 2 ^ (m + 4) * 2 ^ (m + 2) by
          rw [← pow_add, ← pow_add, show 2 * 2 ^ (m + 3 + (m + 2)) = 2 ^ (m + 3 + (m + 2) + 1) by rw [pow_succ]; ring]; congr 1; omega]
      have hlin : (2 ^ (m + 3) * q + (1 + 2 ^ (m + 2))) ^ 2 =
          1 + 2 * 2 ^ (m + 2) + 2 * 2 ^ (m + 3) * q +
          (2 ^ (m + 2) * 2 ^ (m + 2)) +
          (2 ^ (m + 3) * 2 ^ (m + 3)) * q ^ 2 +
          2 * (2 ^ (m + 3) * 2 ^ (m + 2)) * q := by ring
      rw [hlin, hc, hd, he, ha, hb]
      ring
    rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega, hexp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [pow_succ]; ring
    have hpos : 2 ≤ 2 ^ (m + 3) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma orderOf_five_zmod (n : ℕ) (hn : 3 ≤ n) :
    orderOf (ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right n) : (ZMod (2 ^ n))ˣ) =
      2 ^ (n - 2) := by
  have hpow_one : (5 : ZMod (2 ^ n)) ^ (2 ^ (n - 2)) = 1 := by
    have h := five_pow_two_pow_mod (n - 3)
    have he1 : n - 3 + 3 = n := by omega
    have he2 : n - 3 + 2 = n - 1 := by omega
    rw [he1, he2] at h
    have hsq : 5 ^ (2 ^ (n - 2)) = (5 ^ (2 ^ (n - 3))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]; congr 2; omega
    have hdiv : 2 ^ n ∣ (5 ^ (2 ^ (n - 2)) - 1) := by
      have h5m : 5 ^ (2 ^ (n - 3)) = 2 ^ n * (5 ^ (2 ^ (n - 3)) / 2 ^ n) + (1 + 2 ^ (n - 1)) := by
        have := Nat.div_add_mod (5 ^ (2 ^ (n - 3))) (2 ^ n); omega
      set q := 5 ^ (2 ^ (n - 3)) / 2 ^ n
      have h2n : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ]; congr 1; omega
      have h2n2 : 2 ^ n ∣ 2 ^ (n - 1) * 2 ^ (n - 1) := by
        rw [← pow_add]
        exact pow_dvd_pow 2 (by omega)
      have hcalc : (2 ^ n * q + (1 + 2 ^ (n - 1))) ^ 2 =
          1 + (2 ^ n * (2 * q + 2 ^ n * q ^ 2 + 2 * 2 ^ (n - 1) * q + 1) + 2 ^ (n - 1) * 2 ^ (n - 1)) := by
        nlinarith
      rw [hsq, h5m, hcalc]
      obtain ⟨r, hr⟩ := h2n2
      rw [hr]
      refine ⟨2 * q + 2 ^ n * q ^ 2 + 2 * 2 ^ (n - 1) * q + 1 + r, ?_⟩
      rw [Nat.add_sub_cancel_left]; ring
    have : ((5 ^ (2 ^ (n - 2)) : ℕ) : ZMod (2 ^ n)) = 1 := by
      have hge : 1 ≤ 5 ^ (2 ^ (n - 2)) := Nat.one_le_pow _ _ (by norm_num)
      rw [← Nat.cast_one, ← sub_eq_zero, ← Nat.cast_sub hge, ZMod.natCast_eq_zero_iff]
      exact hdiv
    simpa [Nat.cast_pow] using this
  have hpow_ne : (5 : ZMod (2 ^ n)) ^ (2 ^ (n - 3)) ≠ 1 := by
    have h := five_pow_two_pow_mod (n - 3)
    rw [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega] at h
    intro heq
    have hval := congrArg ZMod.val heq
    rw [show (5 : ZMod (2 ^ n)) ^ (2 ^ (n - 3)) = ((5 ^ (2 ^ (n - 3)) : ℕ) : ZMod (2 ^ n)) by simp,
        ZMod.val_natCast, h, show (1 : ZMod (2 ^ n)).val = 1 from by
      have : Fact (1 < 2 ^ n) := ⟨by calc 1 < 2 ^ 3 := by norm_num
                                          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn⟩
      exact ZMod.val_one (2 ^ n)] at hval
    have : 0 < 2 ^ (n - 1) := by positivity
    omega
  let u5 : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right n)
  have hu5_coe : (u5 : ZMod (2 ^ n)) = 5 := by simp [u5]
  have hu5_one : u5 ^ (2 ^ (n - 2)) = 1 := Units.ext (by simpa [hu5_coe] using hpow_one)
  have hu5_ne : u5 ^ (2 ^ (n - 3)) ≠ 1 := fun h => hpow_ne (by simpa [hu5_coe] using congrArg Units.val h)
  have hdvd_ord : orderOf u5 ∣ 2 ^ (n - 2) := orderOf_dvd_of_pow_eq_one hu5_one
  obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  by_contra hne
  rw [hj] at hne
  have hj_lt : j ≤ n - 3 := by
    have : j < n - 2 := lt_of_le_of_ne hj_le (fun he => hne (by rw [he]))
    omega
  have : u5 ^ (2 ^ (n - 3)) = 1 := by
    have hdiv : 2 ^ j ∣ 2 ^ (n - 3) := pow_dvd_pow 2 hj_lt
    rw [← hj] at hdiv
    exact orderOf_dvd_iff_pow_eq_one.mp hdiv
  exact hu5_ne this

private lemma part4 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    unitsInImage (X ^ k) 2 n =
      if Odd k then 2 ^ (n - 1)
      else if n ≤ 2 then 1
      else 2 ^ (n - 2) / Nat.gcd k (2 ^ (n - 2)) := by
  rw [unitsInImage_X_pow_eq_card_pow_image 2 k n Nat.prime_two hk hn]
  by_cases hn2 : n ≤ 2
  · have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · have hc1 : Fintype.card (ZMod (2 ^ 1))ˣ = 1 := by decide
      have hne : (Finset.univ.image fun u : (ZMod (2 ^ 1))ˣ => u ^ k).Nonempty := ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_pow k⟩⟩
      have hle : (Finset.univ.image fun u : (ZMod (2 ^ 1))ˣ => u ^ k).card ≤ 1 := by
        calc _ ≤ (Finset.univ : Finset (ZMod (2 ^ 1))ˣ).card := Finset.card_image_le
          _ = 1 := hc1
      have hpos : 0 < (Finset.univ.image fun u : (ZMod (2 ^ 1))ˣ => u ^ k).card := hne.card_pos
      have heq1 : (Finset.univ.image fun u : (ZMod (2 ^ 1))ˣ => u ^ k).card = 1 := by omega
      rw [heq1]; split_ifs <;> norm_num
    · by_cases hodd : Odd k
      · simp only [hodd, ↓reduceIte]
        obtain ⟨m, rfl⟩ := hodd
        have hsq2 : ∀ u : (ZMod 4)ˣ, u ^ 2 = 1 := by decide
        have hsq : ∀ u : (ZMod 4)ˣ, u ^ (2 * m + 1) = u := by
          intro u; rw [pow_add, pow_mul, hsq2 u, one_pow, one_mul, pow_one]
        have : (Finset.univ.image fun u : (ZMod (2 ^ 2))ˣ => u ^ (2 * m + 1)) = Finset.univ := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨u, hsq u⟩
        rw [this]; decide
      · simp only [hodd, ↓reduceIte, hn2]
        obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
        have hsq : ∀ u : (ZMod 4)ˣ, u ^ 2 = 1 := by decide
        have : (Finset.univ.image fun u : (ZMod (2 ^ 2))ˣ => u ^ (m + m)) = {1} := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨v, rfl⟩
            have : v ^ (m + m) = (v ^ 2) ^ m := by rw [← pow_mul, two_mul]
            rw [this, hsq v, one_pow]
          · rintro rfl; exact ⟨1, one_pow _⟩
        rw [this, Finset.card_singleton]
  · push Not at hn2
    let u5 : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right n)
    have hord5 : orderOf u5 = 2 ^ (n - 2) := orderOf_five_zmod n hn2
    have hcard_u : Fintype.card (ZMod (2 ^ n))ˣ = 2 ^ (n - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    have hneg_not_mem : (-1 : (ZMod (2 ^ n))ˣ) ∉ Subgroup.zpowers u5 := by
      intro hmem
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have h4 : 4 ∣ 2 ^ n := by have := pow_dvd_pow 2 (show 2 ≤ n by omega); simpa using this
      have hu5_eq_pow : ∀ k : ℕ, ZMod.castHom h4 (ZMod 4) ((u5 ^ k : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1 := by
        intro k
        simp only [Units.val_pow_eq_pow_val, map_pow]
        have h54 : ZMod.castHom h4 (ZMod 4) (u5 : ZMod (2 ^ n)) = 1 := by
          have : (u5 : ZMod (2 ^ n)) = 5 := by simp [u5]
          rw [this, map_ofNat]; decide
        rw [h54, one_pow]
      have hpow_nat : ∃ j : ℕ, u5 ^ j = -1 := by
        have hord_pos : 0 < orderOf u5 := by rw [hord5]; positivity
        let j := (m % (orderOf u5 : ℤ)).toNat
        refine ⟨j, ?_⟩
        have hj_int : (j : ℤ) = m % (orderOf u5 : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
        rw [← zpow_natCast, hj_int, zpow_mod_orderOf, hm]
      obtain ⟨j, hj⟩ := hpow_nat
      have hcast := congrArg (fun u : (ZMod (2 ^ n))ˣ => ZMod.castHom h4 (ZMod 4) (u : ZMod (2 ^ n))) hj
      rw [hu5_eq_pow j] at hcast
      simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hcast
      exact (by decide : (1 : ZMod 4) ≠ -1) hcast
    have hgen : ∀ u : (ZMod (2 ^ n))ˣ,
        u ∈ Subgroup.zpowers u5 ∨ (-u) ∈ Subgroup.zpowers u5 := by
      let H : Subgroup (ZMod (2 ^ n))ˣ :=
        Subgroup.zpowers u5 ⊔ Subgroup.zpowers (-1 : (ZMod (2 ^ n))ˣ)
      have hcard_z : Nat.card (Subgroup.zpowers u5) = 2 ^ (n - 2) := by
        rw [Nat.card_zpowers, hord5]
      have hcard_H : Nat.card H = 2 ^ (n - 1) := by
        have hlt : Subgroup.zpowers u5 < H := lt_of_le_of_ne le_sup_left (fun heq => by
          apply hneg_not_mem; rw [heq]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        have hdvd_card : Nat.card H ∣ 2 ^ (n - 1) := by
          rw [← hcard_u, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card H
        have hdvd_sub : 2 ^ (n - 2) ∣ Nat.card H := by
          rw [← hcard_z]; exact Subgroup.card_dvd_of_le hlt.le
        have hne_card : 2 ^ (n - 2) ≠ Nat.card H := by
          intro he
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by rw [hcard_z, he]))
        obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card
        rw [hj] at hdvd_sub hne_card
        have hj_ge : n - 2 ≤ j := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd_sub
        have hj_ne : j ≠ n - 2 := fun he => hne_card (by rw [he])
        have hj_eq : j = n - 1 := by omega
        rw [hj, hj_eq]
      have hH_top : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hcard_H, Nat.card_eq_fintype_card, hcard_u])
      intro u
      have hu : u ∈ H := by rw [hH_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp hu
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      have hpm : (-1 : (ZMod (2 ^ n))ˣ) ^ m = 1 ∨ (-1 : (ZMod (2 ^ n))ˣ) ^ m = -1 := by
        rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · left; rw [show t + t = 2 * t by omega, zpow_mul]; simp
        · right; rw [zpow_add, zpow_mul]; simp
      rcases hpm with h1 | h1
      · left; rw [← hab, h1, mul_one]; exact ha
      · right; rw [← hab, h1, mul_neg, mul_one, neg_neg]; exact ha
    by_cases hodd : Odd k
    · simp only [hodd, ↓reduceIte]
      have hcop : Nat.Coprime k (2 ^ (n - 2)) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat).symm.pow_right _
      have hsurj : (Finset.univ.image fun u : (ZMod (2 ^ n))ˣ => u ^ k) = Finset.univ := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        -- Since order of every element divides 2^(n-2) and k is odd, gcd(k, 2^(n-2)) = 1!
        have hpow_u : u ^ (2 ^ (n - 2)) = 1 := by
          rcases hgen u with hu | hu
          · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
            rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hord5,
                pow_orderOf_eq_one, one_zpow]
          · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
            have hu_eq : u = -(u5 ^ m) := by rw [hm, neg_neg]
            rw [hu_eq, neg_pow]
            have hev : Even (2 ^ (n - 2)) := by
              obtain ⟨t, ht⟩ : ∃ t, n - 2 = t + 1 := ⟨n - 3, by omega⟩
              rw [ht, pow_succ]; exact ⟨2 ^ t, by ring⟩
            rw [hev.neg_one_pow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
                zpow_natCast, ← hord5, pow_orderOf_eq_one, one_zpow]
        have hbez : ∃ a : ℕ, (k * a) % 2 ^ (n - 2) = 1 := by
          have : NeZero (2 ^ (n - 2)) := ⟨by positivity⟩
          have : Fact (1 < 2 ^ (n - 2)) := ⟨by
            calc 1 < 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)⟩
          have huk : IsUnit (k : ZMod (2 ^ (n - 2))) := (ZMod.isUnit_iff_coprime k _).mpr hcop
          obtain ⟨v, hv⟩ := huk
          refine ⟨(v⁻¹ : (ZMod (2 ^ (n - 2)))ˣ).val.val, ?_⟩
          have h1 : ((k * (v⁻¹ : (ZMod (2 ^ (n - 2)))ˣ).val.val : ℕ) : ZMod (2 ^ (n - 2))) = 1 := by
            push_cast; rw [ZMod.natCast_zmod_val, ← hv]; exact Units.mul_inv v
          have hval := congrArg ZMod.val h1
          rwa [ZMod.val_natCast, ZMod.val_one] at hval
        obtain ⟨a, ha⟩ := hbez
        refine ⟨u ^ a, ?_⟩
        rw [← pow_mul, mul_comm a k, ← Nat.div_add_mod (k * a) (2 ^ (n - 2)), ha, pow_add, pow_mul,
            hpow_u, one_pow, one_mul, pow_one]
      rw [hsurj, Finset.card_univ, hcard_u]
    · simp only [hodd, ↓reduceIte, show ¬ n ≤ 2 by omega]
      obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      have hset : (Finset.univ.image fun u : (ZMod (2 ^ n))ˣ => u ^ (m + m)) =
          (Finset.univ.image fun v : Subgroup.zpowers u5 => v ^ (m + m)).image Subtype.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, rfl⟩
          rcases hgen u with hu | hu
          · exact ⟨⟨u, hu⟩ ^ (m + m), ⟨⟨u, hu⟩, rfl⟩, rfl⟩
          · refine ⟨⟨-u, hu⟩ ^ (m + m), ⟨⟨-u, hu⟩, rfl⟩, ?_⟩
            change (-u) ^ (m + m) = u ^ (m + m)
            have hev : Even (m + m) := ⟨m, rfl⟩
            exact hev.neg_pow u
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          exact ⟨v.val, rfl⟩
      rw [hset, Finset.card_image_of_injective _ Subtype.val_injective, card_image_pow_cyclic (m + m)]
      have hc : Fintype.card (Subgroup.zpowers u5) = 2 ^ (n - 2) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord5]
      rw [hc]

private lemma gcd_mul_dvd_mul_gcd (k m p : ℕ) :
    Nat.gcd k (m * p) ∣ Nat.gcd k m * p := by
  have h1 : Nat.gcd k (m * p) ∣ k * p := (Nat.gcd_dvd_left k (m * p)).trans (dvd_mul_right k p)
  have h2 : Nat.gcd k (m * p) ∣ m * p := Nat.gcd_dvd_right k (m * p)
  have := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right] at this

private lemma part5 (p k n : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hn : 1 ≤ n)
    [NeZero (p ^ n)] [NeZero (p ^ (n + 1))] :
    unitsInImage (X ^ k) p n ∣ unitsInImage (X ^ k) p (n + 1) := by
  have hdiv_step : ∀ m : ℕ, 0 < m → m / Nat.gcd k m ∣ (m * p) / Nat.gcd k (m * p) := by
    intro m hm
    obtain ⟨q, hq⟩ := gcd_mul_dvd_mul_gcd k m p
    refine ⟨q, ?_⟩
    have hg1 : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_right k hm
    have hg2 : 0 < Nat.gcd k (m * p) := Nat.gcd_pos_of_pos_right k (mul_pos hm hp.pos)
    have h1 : Nat.gcd k m * (m / Nat.gcd k m) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
    have h2 : Nat.gcd k (m * p) * ((m * p) / Nat.gcd k (m * p)) = m * p :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right k (m * p))
    have h3 : Nat.gcd k (m * p) * ((m / Nat.gcd k m) * q) = m * p := by
      calc Nat.gcd k (m * p) * ((m / Nat.gcd k m) * q)
          = (Nat.gcd k (m * p) * q) * (m / Nat.gcd k m) := by ring
        _ = (Nat.gcd k m * p) * (m / Nat.gcd k m) := by rw [← hq]
        _ = (Nat.gcd k m * (m / Nat.gcd k m)) * p := by ring
        _ = m * p := by rw [h1]
    exact (Nat.eq_of_mul_eq_mul_left hg2 (h2.trans h3.symm)).symm ▸ rfl
  by_cases hp2 : p = 2
  · subst hp2
    rw [part4 k n hk hn, part4 k (n + 1) hk (by omega)]
    by_cases hodd : Odd k
    · simp only [hodd, ↓reduceIte]
      exact pow_dvd_pow 2 (by omega)
    · simp only [hodd, ↓reduceIte]
      by_cases hn2 : n ≤ 2
      · simp [hn2]
      · simp only [hn2, ↓reduceIte, show ¬ n + 1 ≤ 2 by omega]
        have heq : n + 1 - 2 = (n - 2) + 1 := by omega
        rw [heq, pow_succ]
        exact hdiv_step (2 ^ (n - 2)) (by positivity)
  · rw [part3 p k n hp hp2 hk hn, part3 p k (n + 1) hp hp2 hk (by omega)]
    have heq : (p - 1) * p ^ (n + 1 - 1) = ((p - 1) * p ^ (n - 1)) * p := by
      have : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [heq]
    have hpos : 0 < (p - 1) * p ^ (n - 1) := mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
    exact hdiv_step _ hpos

/-! ### Part 6: Counterexamples for general polynomials -/

private lemma unitsInImage_one_add_sq_eq (n : ℕ) [NeZero (3 ^ n)] :
    unitsInImage (1 + X ^ 2) 3 n =
      ((Finset.univ.image fun x : ZMod (3 ^ n) => 1 + x ^ 2).filter
        fun y => y.val.Coprime 3).card := by
  unfold unitsInImage imageSet
  congr 1; ext y; simp

private lemma part6_three :
    ¬ unitsInImage (1 + X ^ 2) 3 2 ∣ unitsInImage (1 + X ^ 2) 3 3 := by
  rw [unitsInImage_one_add_sq_eq 2, unitsInImage_one_add_sq_eq 3]
  have h2 : ((Finset.univ.image fun x : ZMod (3 ^ 2) => 1 + x ^ 2).filter
      fun y => y.val.Coprime 3).card = 4 := by decide
  have h3 : ((Finset.univ.image fun x : ZMod (3 ^ 3) => 1 + x ^ 2).filter
      fun y => y.val.Coprime 3).card = 11 := by decide
  rw [h2, h3]; norm_num

private lemma part6_two :
    ∃ (P : ℤ[X]) (p n : ℕ) (hp : p.Prime), 0 < n ∧
      letI : NeZero p := ⟨hp.ne_zero⟩
      ¬ unitsInImage P p n ∣ unitsInImage P p (n + 1) := by
  refine ⟨1 + X ^ 2, 3, 2, by norm_num, by norm_num, ?_⟩
  exact part6_three

end OMA.S_mo_432164_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_432164_c2.main := by
  refine ⟨OMA.S_mo_432164_c2.Proof.part1, ?_, ?_, OMA.S_mo_432164_c2.Proof.part4, ?_,
    ⟨OMA.S_mo_432164_c2.Proof.part6_three, OMA.S_mo_432164_c2.Proof.part6_two⟩⟩
  · intro P p n hp hn hns
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
    exact OMA.S_mo_432164_c2.Proof.part2 P p n hp hn hns
  · intro p k n hp hp2 hk hn
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    exact OMA.S_mo_432164_c2.Proof.part3 p k n hp hp2 hk hn
  · intro p k n hp hk hn
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
    exact OMA.S_mo_432164_c2.Proof.part5 p k n hp hk hn
