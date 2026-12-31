import OMAReductions.R_wpc_morton_silverman_R2


-- Credit: @antanairesis. Statement by @Dugongue, parent reduction by @adavidzh.
-- The homogeneous substitution argument adapts the form and top-coefficient
-- lemmas of @antanairesis, mo-491655.R1.H1 (8da0a45226a6537b).
-- The only arithmetic questions left are first hits of infinity from zero.
namespace OMA.R_wpc_morton_silverman_R2_H1_R1

open OMA.S_wpc_morton_silverman
open Polynomial Function
open scoped Classical

/-- Cycles marked by infinity followed by zero. -/
def H1 : Prop :=
  ∀ (d D : ℕ), d % 2 = 0 → 2 ≤ d → 1 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
        act p q none = some 0 →
        (∃ n : ℕ, (act p q)^[n] (some 0) = none) →
        ∃ n ≤ L, (act p q)^[n] (some 0) = none

/-- Tails from zero into a fixed point at infinity. -/
def H2 : Prop :=
  ∀ (d D : ℕ), d % 2 = 0 → 2 ≤ d → 1 ≤ D → ∃ T : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
        act p q none = none →
        (∃ n : ℕ, (act p q)^[n] (some 0) = none) →
        (act p q)^[T] (some 0) = none

variable {K : Type} [Field K] {d D : ℕ} {p q : K[X]}

open Finset

/-- The top pair represents the value at infinity. A positive degree excludes
the degenerate pair of a nonzero constant and the zero polynomial. -/
lemma atTop (dpos : 0 < d) (hd : max p.natDegree q.natDegree = d) :
    (p.coeff d ≠ 0 ∨ q.coeff d ≠ 0) ∧
    (if q.coeff d = 0 then none else some (p.coeff d / q.coeff d)) = act p q none := by
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · have hq : q ≠ 0 := fun h0 => by simp [h0] at h
    simp [show d = q.natDegree by omega, coeff_eq_zero_of_natDegree_lt h,
      leadingCoeff_ne_zero.mpr hq, act, h.not_gt, h.ne]
  · have hq : q ≠ 0 := fun h0 => by simp [h, h0] at hd; omega
    have hp : p.coeff d = p.leadingCoeff := by rw [show d = p.natDegree by omega, coeff_natDegree]
    rw [hp]
    simp [show d = q.natDegree by omega, leadingCoeff_ne_zero.mpr hq, act, h]
  · have hp : p ≠ 0 := fun h0 => by simp [h0] at h
    simp [show d = p.natDegree by omega, coeff_eq_zero_of_natDegree_lt h,
      leadingCoeff_ne_zero.mpr hp, act, h]

lemma scaled {a x y : K} (ha : a ≠ 0) (h : x ≠ 0 ∨ y ≠ 0) :
    (a * x ≠ 0 ∨ a * y ≠ 0) ∧
    (if a * y = 0 then none else some (a * x / (a * y))) =
      (if y = 0 then none else some (x / y)) := by
  refine ⟨h.imp (mul_ne_zero ha) (mul_ne_zero ha), ?_⟩
  simp [ha, mul_div_mul_left]

-- Adapted from RP.formFinite and RP.formInf, @antanairesis, mo-491655.R1.H1.
lemma formFinite (e : p.natDegree ≤ d) (x y : K) (hy : y ≠ 0) :
    (∑ i ∈ range (d + 1), p.coeff i * x ^ i * y ^ (d - i)) =
      y ^ d * p.eval (x / y) := by
  rw [eval_eq_sum_range, mul_sum]
  rw [sum_subset (s₁ := range (p.natDegree + 1)) (s₂ := range (d + 1)) (range_mono (by omega))]
  · apply sum_congr rfl
    intro i hi
    have h : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [div_pow, show y ^ d = y ^ (d - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel h]]
    field_simp
  intro i _ hi
  simp only [mem_range] at hi
  simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

lemma formInf (p : K[X]) (d : ℕ) (x : K) :
    (∑ i ∈ range (d + 1), p.coeff i * x ^ i * (0 : K) ^ (d - i)) =
      x ^ d * p.coeff d := by
  rw [sum_eq_single_of_mem d (by simp)]
  · simp [mul_comm]
  intro i hi ne
  simp only [mem_range] at hi
  rw [zero_pow (by omega), mul_zero]

lemma forms (dpos : 0 < d) (hc : IsCoprime p q)
    (hd : max p.natDegree q.natDegree = d) (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    let u := ∑ i ∈ range (d + 1), p.coeff i * x ^ i * y ^ (d - i)
    let v := ∑ i ∈ range (d + 1), q.coeff i * x ^ i * y ^ (d - i)
    (u ≠ 0 ∨ v ≠ 0) ∧ (if v = 0 then none else some (u / v)) =
      act p q (if y = 0 then none else some (x / y)) := by
  dsimp only
  by_cases hy : y = 0
  · subst y
    rw [formInf, formInf, if_pos (rfl : (0 : K) = 0)]
    obtain ⟨h0, hv⟩ := scaled (pow_ne_zero d (h.resolve_right (not_not.mpr rfl))) (atTop dpos hd).1
    exact ⟨h0, hv.trans (atTop dpos hd).2⟩
  rw [formFinite (show p.natDegree ≤ d by omega) x y hy,
    formFinite (show q.natDegree ≤ d by omega) x y hy, if_neg hy, act]
  exact scaled (pow_ne_zero d hy) (hc.map (evalRingHom (x / y))).ne_zero_or_ne_zero

-- As in RP.formTop, the top coefficient is computed before proving it nonzero.
lemma formTop {r s : K[X]} {m : ℕ} (hm : max r.natDegree s.natDegree = m)
    (a : K[X]) (d : ℕ) :
    let A := ∑ i ∈ range (d + 1), C (a.coeff i) * r ^ i * s ^ (d - i)
    A.natDegree ≤ m * d ∧ A.coeff (m * d) =
      ∑ i ∈ range (d + 1), a.coeff i * (r.coeff m) ^ i * (s.coeff m) ^ (d - i) := by
  have hr : r.natDegree ≤ m := by omega
  have hs : s.natDegree ≤ m := by omega
  have splitD (i : ℕ) (hi : i ∈ range (d + 1)) : m * d = i * m + (d - i) * m := by
    rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)), mul_comm]
  simp only [mul_assoc, finsetSum_coeff, coeff_C_mul]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [splitD i hi]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le
      (natDegree_pow_le_of_le i hr) (natDegree_pow_le_of_le (d - i) hs))
  apply sum_congr rfl
  intro i hi
  rw [splitD i hi, coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le i hr)
    (natDegree_pow_le_of_le (d - i) hs), coeff_pow_of_natDegree_le hr,
    coeff_pow_of_natDegree_le hs]

lemma primitive (h : ∀ {E : Type} [Field E] (φ : K[X] →+* E), φ p ≠ 0 ∨ φ q ≠ 0) :
    IsCoprime p q := by
  apply IsRelPrime.isCoprime
  intro z hz₁ hz₂
  by_contra hnu
  obtain ⟨w, -, hw, hwz⟩ := z.exists_monic_irreducible_factor hnu
  let I : Ideal K[X] := Ideal.span {w}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hw
  let : Field (K[X] ⧸ I) := Ideal.Quotient.field I
  exact (h (Ideal.Quotient.mk I)).elim
    (fun hl => hl ((Ideal.Quotient.eq_zero_iff_dvd w _).2 (hwz.trans hz₁)))
    (fun hr => hr ((Ideal.Quotient.eq_zero_iff_dvd w _).2 (hwz.trans hz₂)))

/-- Compose homogeneous pairs. Nonvanishing in every field checks coprimality.
Nonvanishing at the top checks that the degree is the product. -/

lemma composePair {r s : K[X]} {m : ℕ} (dpos : 0 < d) (mpos : 0 < m) (hc : IsCoprime p q)
    (hd : max p.natDegree q.natDegree = d) (hr : IsCoprime r s)
    (hm : max r.natDegree s.natDegree = m) :
    ∃ u v : K[X], IsCoprime u v ∧ max u.natDegree v.natDegree = m * d ∧
      act u v = act p q ∘ act r s := by
  let F (a : K[X]) := ∑ i ∈ range (d + 1), C (a.coeff i) * r ^ i * s ^ (d - i)
  have hcp : IsCoprime (F p) (F q) := by
    apply primitive
    intro E _ φ
    have cp : IsCoprime (p.map (φ.comp C)) (q.map (φ.comp C)) := hc.map (mapRingHom (φ.comp C))
    have hn := forms dpos cp (by simpa only [natDegree_map] using hd) (φ r) (φ s)
      (hr.map φ).ne_zero_or_ne_zero
    simpa only [F, map_sum, map_mul, map_pow, coeff_map, RingHom.comp_apply] using hn.1
  have ht := forms dpos hc hd _ _ (atTop mpos hm).1
  dsimp only at ht
  rw [← (formTop hm p d).2, ← (formTop hm q d).2, (atTop mpos hm).2] at ht
  have hdeg : max (F p).natDegree (F q).natDegree = m * d :=
    le_antisymm (max_le (formTop hm p d).1 (formTop hm q d).1)
      (ht.1.elim (fun h => le_max_of_le_left (le_natDegree_of_ne_zero h))
        (fun h => le_max_of_le_right (le_natDegree_of_ne_zero h)))
  refine ⟨F p, F q, hcp, hdeg, funext ?_⟩
  rintro (_ | x)
  · exact (atTop (Nat.mul_pos mpos dpos) hdeg).2.symm.trans ht.2
  have hx := forms dpos hc hd (r.eval x) (s.eval x) (hr.map (evalRingHom x)).ne_zero_or_ne_zero
  simpa only [comp_apply, act, F, eval_finsetSum, eval_mul, eval_C, eval_pow] using hx.2

lemma iterPair (dpos : 0 < d) (hc : IsCoprime p q) (hd : max p.natDegree q.natDegree = d) (i : ℕ) :
    ∃ u v : K[X], IsCoprime u v ∧ max u.natDegree v.natDegree = d ^ i ∧
      act u v = (act p q)^[i] := by
  induction i
  case zero =>
    refine ⟨X, 1, isCoprime_one_right, by simp, ?_⟩
    funext x
    cases x <;> simp [act]
  case succ i ih =>
    obtain ⟨u, v, huv, duv, hu⟩ := ih
    simpa only [pow_succ, iterate_succ', hu] using composePair dpos (pow_pos dpos i) hc hd huv duv

lemma transport {r s u v : K[X]} (dpos : 0 < d) (hc : IsCoprime p q)
    (hd : max p.natDegree q.natDegree = d)
    (hr : IsCoprime r s) (hrd : max r.natDegree s.natDegree = 1)
    (hu : IsCoprime u v) (hud : max u.natDegree v.natDegree = 1)
    (hi : LeftInverse (act u v) (act r s)) :
    ∃ a b : K[X], IsCoprime a b ∧ max a.natDegree b.natDegree = d ∧
      Semiconj (act r s) (act p q) (act a b) := by
  obtain ⟨A, B, hab, de, h⟩ := composePair dpos Nat.one_pos hc hd hu hud
  obtain ⟨a, b, hc', dc, h'⟩ := composePair Nat.one_pos (Nat.mul_pos Nat.one_pos dpos) hr hrd hab de
  exact ⟨a, b, hc', by simpa using dc, fun x => by simp only [h', h, comp_apply, hi x]⟩

lemma center (dpos : 0 < d) (hc : IsCoprime p q) (hd : max p.natDegree q.natDegree = d) (x : K) :
    ∃ (u v : K[X]) (F : Option K → Option K), IsCoprime u v ∧
      max u.natDegree v.natDegree = d ∧ Injective F ∧ F none = none ∧ F (some x) = some 0 ∧
      Semiconj F (act p q) (act u v) := by
  have hi : LeftInverse (act (X + C x) 1) (act (X - C x) 1) := by
    rintro (_ | y) <;> simp [act]
  obtain ⟨u, v, hu, du, hF⟩ := transport dpos hc hd (r := X - C x) (u := X + C x)
    isCoprime_one_right (by simp) isCoprime_one_right (by simp) hi
  exact ⟨u, v, act (X - C x) 1, hu, du, hi.injective, by simp [act], by simp [act], hF⟩

lemma inversion (dpos : 0 < d) (hc : IsCoprime p q) (hd : max p.natDegree q.natDegree = d) :
    ∃ (u v : K[X]) (F : Option K → Option K), IsCoprime u v ∧
      max u.natDegree v.natDegree = d ∧ Injective F ∧ F (some 0) = none ∧
      Semiconj F (act p q) (act u v) := by
  have hi : Involutive (act (1 : K[X]) X) := by
    rintro (_ | x)
    · simp [act]
    by_cases h : x = 0 <;> simp [act, h]
  obtain ⟨u, v, hu, du, hF⟩ := transport dpos hc hd (s := X) (v := X)
    isCoprime_one_left (by simp) isCoprime_one_left (by simp) hi
  exact ⟨u, v, act 1 X, hu, du, hi.injective, by simp [act], hF⟩

lemma pole (dpos : 0 < d) (hc : IsCoprime p q) (hd : max p.natDegree q.natDegree = d) (a : Option K) :
    ∃ (u v : K[X]) (F : Option K → Option K), IsCoprime u v ∧
      max u.natDegree v.natDegree = d ∧ Injective F ∧ F a = none ∧
      Semiconj F (act p q) (act u v) := by
  rcases a with _ | x
  · exact ⟨p, q, id, hc, hd, injective_id, rfl, fun _ => rfl⟩
  obtain ⟨r, s, F, hr, dr, iF, _, hx, hF⟩ := center dpos hc hd x
  obtain ⟨u, v, G, hu, du, iG, hz, hG⟩ := inversion dpos hr dr
  exact ⟨u, v, G ∘ F, hu, du, iG.comp iF, (congrArg G hx).trans hz,
    fun t => (congrArg G (hF t)).trans (hG (F t))⟩

lemma markPair (dpos : 0 < d) (hc : IsCoprime p q) (hd : max p.natDegree q.natDegree = d)
    {a b : Option K} (hab : a ≠ b) :
    ∃ (u v : K[X]) (F : Option K → Option K), IsCoprime u v ∧
      max u.natDegree v.natDegree = d ∧ Injective F ∧ F a = none ∧ F b = some 0 ∧
      Semiconj F (act p q) (act u v) := by
  obtain ⟨r, s, F, hr, dr, iF, ha, hF⟩ := pole dpos hc hd a
  obtain ⟨x, hb⟩ := Option.ne_none_iff_exists'.mp (show F b ≠ none from
    fun h => hab (iF (ha.trans h.symm)))
  obtain ⟨u, v, G, hu, du, iG, hi, hz, hG⟩ := center dpos hr dr x
  exact ⟨u, v, G ∘ F, hu, du, iG.comp iF, (congrArg G ha).trans hi,
    (congrArg G hb).trans hz, fun t => (congrArg G (hF t)).trans (hG (F t))⟩

lemma crossDegree {r s : K[X]} (hc : IsCoprime p q) (hr : IsCoprime r s)
    (h : p * s = r * q) : r.natDegree ≤ p.natDegree := by
  by_cases hp : p = 0
  · have hq := hc.ne_zero_or_ne_zero.resolve_left (not_not.mpr hp)
    simp_all
  exact natDegree_le_of_dvd (hr.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right r q)) hp

lemma crossEval {r s : K[X]} {x : K} (h : act p q (some x) = act r s (some x)) :
    (p * s - r * q).IsRoot x := by
  simp only [act, IsRoot.def, eval_sub, eval_mul, sub_eq_zero] at h ⊢
  split_ifs at h <;> simp_all [div_eq_div_iff]

lemma coincidence {r s : K[X]} {m : ℕ} (hc : IsCoprime p q)
    (hd : max p.natDegree q.natDegree = d) (hr : IsCoprime r s)
    (hm : max r.natDegree s.natDegree = m) (hlt : d < m) :
    ∃ S : Set (Option K), S.Finite ∧ S.ncard ≤ d + m + 1 ∧
      ∀ x, act p q x = act r s x → x ∈ S := by
  let R := p * s - r * q
  have hR : R ≠ 0 := by
    intro h
    have eq : p * s = r * q := sub_eq_zero.mp h
    have hs := crossDegree hc.symm hr.symm (show q * r = s * p by rw [mul_comm, ← eq, mul_comm])
    exact hlt.not_ge (hm ▸ hd ▸ max_le_max (crossDegree hc hr eq) hs)
  have hdeg : R.natDegree ≤ d + m := (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  let A : Set K := ↑R.roots.toFinset
  have hA : A.Finite := Finset.finite_toSet _
  refine ⟨insert none (some '' A), (hA.image _).insert _, ?_, ?_⟩
  · refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ((Set.ncard_image_le hA).trans ?_) _)
    exact (Set.ncard_coe_finset R.roots.toFinset).le.trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg))
  rintro (_ | x) hx
  · exact Set.mem_insert _ _
  exact .inr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hR).mpr (crossEval hx)), rfl⟩

lemma cycles (h₁ : H1) (he : d % 2 = 0) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ L : ℕ, 0 < L ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
        ∀ x n, 0 < n → (act p q)^[n] x = x → (act p q)^[L] x = x := by
  obtain ⟨B, hb⟩ := h₁ d D he hd hD
  refine ⟨(B + 1).factorial, Nat.factorial_pos _, ?_⟩
  intro K _ _ hK p q hc hdeg x n hn hret
  by_cases hx : x = act p q x
  · exact iterate_fixed hx.symm _
  obtain ⟨u, v, F, huv, duv, hi, ha, hz, hs⟩ := markPair (by omega) hc hdeg hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hf : act u v none = some 0 := by rw [← ha, ← hs, hz]
  obtain ⟨k, hk, hhit⟩ := hb K hK u v huv duv hf
    ⟨j, by rw [← hz, ← hs.iterate_right j, ← iterate_succ_apply, hret, ha]⟩
  have hper : (act p q)^[k + 1] x = x := hi (by rw [iterate_succ_apply, hs.iterate_right k, hz, hhit, ha])
  exact IsPeriodicPt.trans_dvd (f := act p q) (x := x) (m := k + 1) hper
    (Nat.dvd_factorial (Nat.succ_pos k) (Nat.succ_le_succ hk))

lemma tails (h₂ : H2) (he : d % 2 = 0) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ T : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
        ∀ x n, act p q ((act p q)^[n] x) = (act p q)^[n] x →
          (act p q)^[T] x = (act p q)^[T + 1] x := by
  obtain ⟨T, hb⟩ := h₂ d D he hd hD
  refine ⟨T, ?_⟩
  intro K _ _ hK p q hc hdeg x n hfix
  by_cases hy : (act p q)^[n] x = x
  · rw [iterate_succ_apply, show act p q x = x by simpa only [hy] using hfix]
  obtain ⟨u, v, F, huv, duv, hi, ha, hb', hs⟩ := markPair (by omega) hc hdeg hy
  have hf : act u v none = none := by rw [← ha, ← hs, hfix]
  have hhit := hb K hK u v huv duv hf ⟨n, by rw [← hb', ← hs.iterate_right n, ha]⟩
  apply hi
  rw [iterate_succ_apply', hs, hs.iterate_right T, hb', hhit, hf]

lemma eventual {α : Type} {f : α → α} {L : ℕ} (hL : 0 < L)
    (hc : ∀ x n, 0 < n → f^[n] x = x → f^[L] x = x) {x : α} (hx : IsPreperiodic f x) :
    ∃ n : ℕ, f^[L] ((f^[L])^[n] x) = (f^[L])^[n] x := by
  obtain ⟨m, k, hk, hmk⟩ := hx
  rw [add_comm, iterate_add_apply] at hmk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left m hL)
  use m
  rw [← iterate_mul, ← iterate_add_apply, hr, show L + (m + r) = r + (L + m) by omega,
    iterate_add_apply, iterate_add_apply, hc _ k hk hmk.symm, ← iterate_add_apply, add_comm]

theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R2.H1 := by
  intro h₁ h₂ d D he hd hD
  obtain ⟨L, hL, hcy⟩ := cycles h₁ he hd hD
  have he' : d ^ L % 2 = 0 := Nat.even_iff.mp ((Nat.even_iff.mpr he).pow_of_ne_zero hL.ne')
  have hd' : 2 ≤ d ^ L := Nat.one_lt_pow hL.ne' hd
  obtain ⟨T, ht⟩ := tails h₂ he' hd' hD
  refine ⟨(d ^ L) ^ T + (d ^ L) ^ (T + 1) + 1, ?_⟩
  intro K _ _ hK p q hc hdeg
  obtain ⟨a, b, hab, dab, hpow⟩ := iterPair (by omega) hc hdeg L
  obtain ⟨u, v, huv, duv, hT⟩ := iterPair (by omega) hab dab T
  obtain ⟨r, s, hrs, drs, hS⟩ := iterPair (by omega) hab dab (T + 1)
  obtain ⟨S, hfin, hcard, hsub⟩ := coincidence huv duv hrs drs (Nat.pow_lt_pow_right hd' (Nat.lt_succ_self T))
  suffices h : {x | IsPreperiodic (act p q) x} ⊆ S from
    ⟨(Set.ncard_le_ncard h hfin).trans hcard, hfin.subset h⟩
  intro x hx
  have hfix := eventual hL (hcy K hK p q hc hdeg) (x := x) hx
  rw [← hpow] at hfix
  exact hsub x (by simpa only [hT, hS] using hfix.elim (ht K hK a b hab dab x))

end OMA.R_wpc_morton_silverman_R2_H1_R1
