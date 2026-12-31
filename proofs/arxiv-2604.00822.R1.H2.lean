import OMAReductions.R_arxiv_2604_00822_R1

-- Credit: @Qwert-ly

namespace OMA.P_arxiv_2604_00822_R1_H2

open Polynomial Finset OMA.S_arxiv_2604_00822

variable {p : ℕ}

-- Clear both parameter denominators before factoring the two triples.
private lemma triples {R : Type*} [CommRing R] (w a r s x : R)
    (hw : w ^ 2 + w + 1 = 0) (ht : w ^ 3 = 1)
    (hr : a * r = a - 1) (hs : (1 - a) * s = 1) :
    let A := w - w ^ 2 * x
    let B := x - 1
    a * (1 - a) * (A * (A - B) * (A - a * B) * (A - r * B) * (A - s * B) * B) =
      (x ^ 3 - 1) * (((a + w ^ 2) * x) ^ 3 - (a + w) ^ 3) := by
  intro A B
  let U := (a + w ^ 2) * x
  let V := a + w
  have cube (u v : R) :
      (u - v) * (u - w * v) * (u - w ^ 2 * v) = u ^ 3 - v ^ 3 := by
    linear_combination (u - v) * (v ^ 2 * ht - u * v * hw)
  have hA : A = -(w ^ 2) * (x - w ^ 2) := by
    dsimp only [A]
    linear_combination -w * ht
  have hB : A - B = w * (x - w) := by
    dsimp only [A, B]
    linear_combination (1 - x) * hw
  have h0 : A - a * B = -(U - V) := by
    dsimp only [A, B, U, V]
    ring
  have h1 : a * (A - r * B) = w * (U - w * V) := by
    dsimp only [A, B, U, V]
    linear_combination (1 - x) * (a * hw + hr + ht)
  have h2 : (1 - a) * (A - s * B) = w ^ 2 * (U - w ^ 2 * V) := by
    dsimp only [A, B, U, V]
    linear_combination (1 - x) * (hw + hs) + (a * w + w ^ 2 - x * w) * ht
  have hfirst : A * (A - B) * B = -(x ^ 3 - 1) := by
    rw [hB, hA]
    change -(w ^ 2) * (x - w ^ 2) * (w * (x - w)) * (x - 1) = _
    calc
      _ = -(w ^ 3) * ((x - 1) * (x - w * 1) * (x - w ^ 2 * 1)) := by ring
      _ = _ := by rw [cube, ht]; ring
  calc
    _ = (A * (A - B) * B) * (A - a * B) * (a * (A - r * B)) *
          ((1 - a) * (A - s * B)) := by ring
    _ = (x ^ 3 - 1) * (w ^ 3 * ((U - V) * (U - w * V) * (U - w ^ 2 * V))) := by
      rw [hfirst, h0, h1, h2]
      ring
    _ = _ := by rw [ht, one_mul, cube]

private noncomputable def subst₂ (A B : (ZMod p)[X]) :=
  MvPolynomial.eval₂Hom (C : ZMod p →+* (ZMod p)[X]) ![A, B]

private lemma curve_hom [Fact p.Prime] (a : ZMod p) (A B : (ZMod p)[X]) :
    (curvePolynomial p a).natDegree ≤ 5 ∧
    subst₂ A B ((curvePolynomial p a).homogenize 6) =
      A * (A - B) * (A - C a * B) * (A - C ((a - 1) / a) * B) *
        (A - C ((1 - a)⁻¹) * B) * B := by
  have hX : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X.le
  have h2 := natDegree_mul_le_of_le hX (natDegree_X_sub_C_le (1 : ZMod p))
  have h3 := natDegree_mul_le_of_le h2 (natDegree_X_sub_C_le a)
  have h4 := natDegree_mul_le_of_le h3 (natDegree_X_sub_C_le ((a - 1) / a))
  have h5 := natDegree_mul_le_of_le h4 (natDegree_X_sub_C_le ((1 - a)⁻¹))
  rw [C_1] at h2 h3 h4 h5
  refine ⟨h5, ?_⟩
  have hpad := homogenize_mul (curvePolynomial p a) 1 h5
    (show (1 : (ZMod p)[X]).natDegree ≤ 1 by simp)
  rw [mul_one] at hpad
  rw [hpad, curvePolynomial, homogenize_mul _ _ h4 (natDegree_X_sub_C_le _),
    homogenize_mul _ _ h3 (natDegree_X_sub_C_le _),
    homogenize_mul _ _ h2 (natDegree_X_sub_C_le _),
    homogenize_mul _ _ hX (show (X - 1 : (ZMod p)[X]).natDegree ≤ 1 by
      simpa only [C_1] using natDegree_X_sub_C_le (1 : ZMod p))]
  simp [subst₂]

private lemma hom_power (P : (ZMod p)[X]) (hP : P.natDegree ≤ 5) (m : ℕ) :
    (P ^ m).homogenize (m * 6) = P.homogenize 6 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul, homogenize_mul _ _
      (natDegree_pow_le_of_le m (hP.trans (by decide : 5 ≤ 6))) (hP.trans (by decide : 5 ≤ 6)),
      ih, pow_succ]

private lemma hom_sum (P A B : (ZMod p)[X]) {D : ℕ} (hd : P.natDegree ≤ D) :
    subst₂ A B (P.homogenize D) =
      ∑ i ∈ range (D + 1), C (P.coeff i) * (A ^ i * B ^ (D - i)) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  rw [homogenize_finsetSum, _root_.map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [homogenize_C_mul, homogenize_X_pow (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp [subst₂]

-- A multiple of p plus a degree at most p - 3 misses both target indices.
private lemma gap [Fact p.Prime] (P Q : (ZMod p)[X]) (hp : 5 ≤ p) (hQ : Q.natDegree ≤ p - 3)
    {n : ℕ} (hn : n = p - 1 ∨ n = 2 * p - 2) : (P ^ p * Q).coeff n = 0 := by
  rw [← map_frobenius_expand p, ZMod.frobenius_zmod, Polynomial.map_id, coeff_mul]
  apply sum_eq_zero
  rintro ⟨i, j⟩ hij
  have he : i + j = n := mem_antidiagonal.mp hij
  change (expand (ZMod p) p P).coeff i * Q.coeff j = 0
  by_cases hj : p - 3 < j
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hj), mul_zero]
  have hnd : ¬ p ∣ i := by
    intro hi
    by_cases h : i ≤ p
    · have := Nat.le_of_dvd (by omega : 0 < i) hi
      omega
    · have := Nat.le_of_dvd (by omega : 0 < i - p) (Nat.dvd_sub hi (dvd_refl p))
      omega
  rw [coeff_expand (by omega : 0 < p), if_neg hnd, zero_mul]

private lemma transfer [Fact p.Prime] {a : ZMod p} (hp : 5 ≤ p) (h : HasZeroCartierManinMatrix p a)
    (A B : (ZMod p)[X]) (ha : A.natDegree ≤ 1) (hb : B.natDegree ≤ 1)
    {m n : ℕ} (hm : (p - 1) / 2 = m) (hn : n = p - 1 ∨ n = 2 * p - 2)
    (he : 2 * m = p - 1) :
    ((subst₂ A B ((curvePolynomial p a).homogenize 6)) ^ m).coeff n = 0 := by
  let F := curvePolynomial p a ^ m
  have hd : (curvePolynomial p a).natDegree ≤ 5 := (curve_hom a A B).1
  have hf : F.natDegree ≤ m * 5 := natDegree_pow_le_of_le m hd
  change ∀ i j : Fin 2, (curvePolynomial p a ^ ((p - 1) / 2)).coeff
    (p * (i.val + 1) - (j.val + 1)) = 0 at h
  rw [hm] at h
  have h00 : F.coeff (p - 1) = 0 := by simpa [F] using h 0 0
  have h01 : F.coeff (p - 2) = 0 := by simpa [F] using h 0 1
  have h10 : F.coeff (p * 2 - 1) = 0 := h 1 0
  have h11 : F.coeff (p * 2 - 2) = 0 := h 1 1
  rw [← _root_.map_pow, ← hom_power _ hd, hom_sum F A B (hf.trans (by omega : m * 5 ≤ m * 6)),
    finsetSum_coeff]
  apply sum_eq_zero
  intro r _
  rw [coeff_C_mul]
  by_cases hz : F.coeff r = 0
  · exact mul_eq_zero_of_left hz _
  have hr5 : r ≤ m * 5 := (le_natDegree_of_ne_zero hz).trans hf
  have hne : r ≠ p - 1 ∧ r ≠ p - 2 ∧ r ≠ p * 2 - 1 ∧ r ≠ p * 2 - 2 :=
    ⟨fun e => hz (e.symm ▸ h00), fun e => hz (e.symm ▸ h01),
     fun e => hz (e.symm ▸ h10), fun e => hz (e.symm ▸ h11)⟩
  apply mul_eq_zero_of_right
  have aux (i j t u : ℕ) (h₁ : r = i * p + t) (h₂ : m * 6 - r = j * p + u)
      (htu : t + u ≤ p - 3) :
      (A ^ r * B ^ (m * 6 - r)).coeff n = 0 := by
    rw [h₂, h₁, pow_add, pow_add B, pow_mul, pow_mul B,
      mul_mul_mul_comm, ← mul_pow]
    refine gap _ _ hp ?_ hn
    exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le t ha)
      (natDegree_pow_le_of_le u hb)).trans (by omega)
  by_cases h₁ : r < p
  · apply aux 0 2 r (p - 3 - r) <;> omega
  by_cases h₂ : r < 2 * p
  · apply aux 1 1 (r - p) (2 * p - 3 - r) <;> omega
  · apply aux 2 0 (r - 2 * p) (m * 6 - r) <;> omega

private noncomputable def quad (d : ZMod p) (m : ℕ) : (ZMod p)[X] :=
  ((X - C 1) * (X - C d)) ^ m

private lemma transform [Fact p.Prime] {a w : ZMod p} (ha : a ≠ 0) (hb : a ≠ 1)
    (hw : w ^ 2 + w + 1 = 0) (ht : w ^ 3 = 1) :
    let A := C w - C w ^ 2 * X
    let B := (X - 1 : (ZMod p)[X])
    C (a * (1 - a)) * subst₂ A B ((curvePolynomial p a).homogenize 6) =
      (X ^ 3 - 1) * ((C (a + w ^ 2) * X) ^ 3 - C (a + w) ^ 3) := by
  intro A B
  have hr : a * ((a - 1) / a) = a - 1 := mul_div_cancel₀ _ ha
  have hs : (1 - a) * (1 - a)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hb.symm)
  have hw' := congrArg (C : ZMod p →+* (ZMod p)[X]) hw
  have ht' := congrArg (C : ZMod p →+* (ZMod p)[X]) ht
  have hr' := congrArg (C : ZMod p →+* (ZMod p)[X]) hr
  have hs' := congrArg (C : ZMod p →+* (ZMod p)[X]) hs
  simp only [_root_.map_add, _root_.map_pow, _root_.map_one, _root_.map_zero,
    _root_.map_mul, _root_.map_sub] at hw' ht' hr' hs'
  rw [(curve_hom a A B).2, _root_.map_mul, _root_.map_sub, _root_.map_one,
    _root_.map_add, _root_.map_pow, _root_.map_add]
  exact triples _ _ _ _ X hw' ht' hr' hs'

private lemma reduced [Fact p.Prime] {a w : ZMod p} {k : ℕ} (hp : 5 ≤ p) (hk : p = 6 * k + 1)
    (ha : a ≠ 0) (hb : a ≠ 1) (hq : a ^ 2 - a + 1 ≠ 0)
    (h : HasZeroCartierManinMatrix p a) (hw : w ≠ 1) (ht : w ^ 3 = 1) :
    ∃ d : ZMod p, d ^ (2 * k) = 1 ∧
      (quad d (3 * k)).coeff (2 * k) = 0 ∧ (quad d (3 * k)).coeff (4 * k) = 0 := by
  have hw' : w ^ 2 + w + 1 = 0 := by
    exact (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
      linear_combination ht)).resolve_left (sub_ne_zero.mpr hw)
  have hn : (a + w) * (a + w ^ 2) ≠ 0 := by
    rw [show (a + w) * (a + w ^ 2) = a ^ 2 - a + 1 by linear_combination a * hw' + ht]
    exact hq
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hn
  let c := (a + w) / (a + w ^ 2)
  let d := c ^ 3
  have hd : d ^ (2 * k) = 1 := by
    dsimp only [d]
    rw [← pow_mul, show 3 * (2 * k) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hu hv)
  let A : (ZMod p)[X] := C w - C w ^ 2 * X
  let B : (ZMod p)[X] := X - 1
  have hA : A.natDegree ≤ 1 := by
    rw [show A = C w - C (w ^ 2) * X by simp only [A, _root_.map_pow]]
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X.le))
  have hB : B.natDegree ≤ 1 := by
    simpa only [B, C_1] using natDegree_X_sub_C_le (1 : ZMod p)
  let H := subst₂ A B ((curvePolynomial p a).homogenize 6)
  have hc : C (a + w) = C (a + w ^ 2) * C c := by
    rw [← _root_.map_mul, show (a + w ^ 2) * c = a + w from mul_div_cancel₀ _ hv]
  have he : C (a * (1 - a)) * H =
      C ((a + w ^ 2) ^ 3) * expand (ZMod p) 3 ((X - C 1) * (X - C d)) := by
    unfold H A B
    rw [transform ha hb hw' ht, hc]
    simp only [_root_.map_mul, _root_.map_sub, _root_.map_pow, _root_.map_one, expand_X, expand_C,
      d]
    ring
  have ep : C ((a * (1 - a)) ^ (3 * k)) * H ^ (3 * k) =
      C (((a + w ^ 2) ^ 3) ^ (3 * k)) * expand (ZMod p) 3 (quad d (3 * k)) := by
    unfold quad
    rw [_root_.map_pow C, _root_.map_pow C ((a + w ^ 2) ^ 3),
      _root_.map_pow (expand (ZMod p) 3), ← mul_pow, ← mul_pow, he]
  have vanish (i : ℕ) (hi : i * 3 = p - 1 ∨ i * 3 = 2 * p - 2) :
      (quad d (3 * k)).coeff i = 0 := by
    have hz : (H ^ (3 * k)).coeff (i * 3) = 0 :=
      transfer hp h A B hA hB (by omega) hi (by omega)
    have eq := congrArg (fun P : (ZMod p)[X] => P.coeff (i * 3)) ep
    change (C _ * H ^ (3 * k)).coeff (i * 3) = (C _ * expand _ 3 _).coeff (i * 3) at eq
    rw [coeff_C_mul, hz, mul_zero, coeff_C_mul, coeff_expand_mul (by decide : 0 < 3)] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ hv))
  exact ⟨d, hd, vanish _ (by omega), vanish _ (by omega)⟩

-- Work on one nontrivial coset of the cubes.
private lemma coset_card [Fact p.Prime] {n : ℕ} (hn : 0 < n) {g z : ZMod p}
    (hg : g ≠ 0) (hz : orderOf z = n) :
    (nthRootsFinset n (g ^ n)).card = n := by
  apply le_antisymm
  · rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  apply le_card_of_inj_on_range (fun i => g * z ^ i)
  · intro i _
    rw [mem_nthRootsFinset hn, mul_pow, pow_right_comm z, ← hz, pow_orderOf_eq_one,
      one_pow, mul_one]
  · intro i hi j hj e
    exact pow_injOn_Iio_orderOf (x := z) (show i < orderOf z by omega)
      (show j < orderOf z by omega) (mul_left_cancel₀ hg e)

private lemma coset_sum [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : ZMod p}
    (hz : orderOf z = n) (w : ZMod p) {i : ℕ} (hi : ¬ n ∣ i) :
    ∑ u ∈ nthRootsFinset n w, u ^ i = 0 := by
  have ht : z ^ n = 1 := hz ▸ pow_orderOf_eq_one z
  have hne : z ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at ht
    exact zero_ne_one ht
  have hzi : z ^ i ≠ 1 := by
    intro e
    exact hi (hz ▸ orderOf_dvd_of_pow_eq_one e)
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hzi)
  rw [sub_mul, one_mul, mul_sum, sub_eq_zero]
  apply sum_bijective (z * ·) (mulLeft_bijective₀ z hne)
  · intro u
    rw [mem_nthRootsFinset hn, mem_nthRootsFinset hn, mul_pow, ht, one_mul]
  · intro u _
    exact (mul_pow z u i).symm

private lemma quad_sum [Fact p.Prime] {k : ℕ} (hk : 0 < k) {z w d : ZMod p}
    (hz : orderOf z = 2 * k) (hw : w ^ 3 = 1)
    (hc : (nthRootsFinset (2 * k) w).card = 2 * k)
    (h1 : (quad d (3 * k)).coeff (2 * k) = 0)
    (h2 : (quad d (3 * k)).coeff (4 * k) = 0) :
    ∑ u ∈ nthRootsFinset (2 * k) w, (quad d (3 * k)).eval u =
      ((2 * k : ℕ) : ZMod p) * (d ^ (3 * k) + 1) := by
  let Q := quad d (3 * k)
  let S := nthRootsFinset (2 * k) w
  have hm : Q.Monic := ((monic_X_sub_C 1).mul (monic_X_sub_C d)).pow _
  have hd : Q.natDegree = 6 * k := by
    unfold Q quad
    rw [natDegree_pow, natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have htop : Q.coeff (6 * k) = 1 := hd ▸ hm.coeff_natDegree
  have hbot : Q.coeff 0 = d ^ (3 * k) := by
    rw [coeff_zero_eq_eval_zero]
    simp [Q, quad]
  have hn : 0 < 2 * k := by omega
  have hpow (u : ZMod p) (hu : u ∈ S) : u ^ (6 * k) = 1 := by
    rw [show 6 * k = 2 * k * 3 by omega, pow_mul, (mem_nthRootsFinset hn w).mp hu, hw]
  change ∑ u ∈ S, Q.eval u = _
  simp_rw [eval_eq_sum_range' (show Q.natDegree < 6 * k + 1 by omega)]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (6 * k + 1),
        ((if i = 0 then ((2 * k : ℕ) : ZMod p) * d ^ (3 * k) else 0) +
         (if i = 6 * k then ((2 * k : ℕ) : ZMod p) else 0)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [← mul_sum]
      by_cases e : i = 0
      · subst i
        rw [hbot, if_pos rfl, if_neg (by omega : 0 ≠ 6 * k), add_zero]
        simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, S, hc]
        exact mul_comm _ _
      rw [if_neg e, zero_add]
      by_cases f : i = 6 * k
      · subst i
        rw [htop, one_mul, if_pos rfl, sum_congr rfl hpow, sum_const, nsmul_eq_mul, mul_one, hc]
      rw [if_neg f]
      by_cases hdiv : 2 * k ∣ i
      · obtain ⟨j, hj⟩ := hdiv
        have hj' : j < 4 := by
          by_contra! h
          have := Nat.mul_le_mul_left (2 * k) h
          omega
        have hzero : Q.coeff i = 0 := by
          have cases' : i = 2 * k ∨ i = 4 * k := by interval_cases j <;> omega
          rcases cases' with rfl | rfl
          · exact h1
          · exact h2
        rw [hzero, zero_mul]
      · rw [coset_sum hn hz w hdiv, mul_zero]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq_of_mem' (range (6 * k + 1)) 0 _ (mem_range.mpr (by omega)),
        sum_ite_eq_of_mem' (range (6 * k + 1)) (6 * k) _ (mem_range.mpr (by omega))]
      ring

private lemma coset_prod [Fact p.Prime] {n : ℕ} (hn : 0 < n) {d w : ZMod p}
    (hd : d ^ n = 1) (hw : w ≠ 1) (hc : (nthRootsFinset n w).card = n) :
    ∏ u ∈ nthRootsFinset n w, quadraticChar (ZMod p) ((u - 1) * (u - d)) = 1 := by
  let S := nthRootsFinset n w
  have hd0 : d ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at hd
    exact zero_ne_one hd
  have hprod : ∏ u ∈ S, (u - d) = ∏ u ∈ S, (u - 1) := by
    calc
      _ = ∏ u ∈ S, d * (u - 1) := by
        symm
        apply prod_bijective (d * ·) (mulLeft_bijective₀ d hd0)
        · intro u
          unfold S
          rw [mem_nthRootsFinset hn, mem_nthRootsFinset hn, mul_pow, hd, one_mul]
        · intro u _
          rw [mul_sub, mul_one]
      _ = _ := by rw [prod_mul_distrib, prod_const, hc, hd, one_mul]
  have hnz : ∏ u ∈ S, (u - 1) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro u hu
    apply sub_ne_zero.mpr
    intro e
    have he := (mem_nthRootsFinset hn w).mp hu
    rw [e, one_pow] at he
    exact hw he.symm
  rw [← map_prod, prod_mul_distrib, hprod, ← pow_two]
  exact quadraticChar_sq_one' hnz

private lemma signs {α : Type*} (S : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ S, f x = 1 ∨ f x = -1) (hp : ∏ x ∈ S, f x = 1) :
    ∃ b : ℕ, b ≤ S.card ∧ Even b ∧
      ∑ x ∈ S, f x = (S.card : ℤ) - 2 * (b : ℤ) := by
  let N := S.filter fun x => f x = -1
  refine ⟨N.card, card_filter_le _ _, ?_, ?_⟩
  · apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp
    refine Eq.trans ?_ hp
    rw [← prod_const]
    unfold N
    rw [prod_filter]
    apply prod_congr rfl
    intro x hx
    rcases hf x hx with h | h <;> simp [h]
  · have e : (∑ x ∈ S, f x) =
        ∑ x ∈ S, ((1 : ℤ) - (if f x = -1 then 2 else 0)) := by
      apply sum_congr rfl
      intro x hx
      rcases hf x hx with h | h <;> norm_num [h]
    rw [e, sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_comm _ (2 : ℤ)]

private lemma impossible {k b : ℕ} (hk : p = 6 * k + 1) (ho : k % 2 = 1)
    (hb : b ≤ 2 * k) (he : Even b) {t : ℤ} (ht : t = 1 ∨ t = -1)
    (eq : (((((2 * k : ℕ) : ℤ) - 2 * (b : ℤ)) : ℤ) : ZMod p) =
      ((2 * k : ℕ) : ZMod p) * ((t : ZMod p) + 1)) : False := by
  let v : ℤ := ((2 * k : ℕ) : ℤ) - 2 * (b : ℤ) - ((2 * k : ℕ) : ℤ) * (t + 1)
  have hv : (p : ℤ) ∣ v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold v
    rw [Int.cast_sub, eq, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, sub_self]
  obtain ⟨j, hj⟩ := he
  have hne : v ≠ 0 := by unfold v; rcases ht with rfl | rfl <;> simp <;> omega
  have hle := Int.natAbs_le_of_dvd_ne_zero hv hne
  unfold v at hle
  rcases ht with rfl | rfl <;> simp at hle <;> omega

theorem main : OMA.R_arxiv_2604_00822_R1.H2 := by
  intro p _ hp h12
  unfold superspecialCount
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨a, ha, hb, hq, h⟩
  let k := (p - 1) / 6
  have hk : p = 6 * k + 1 := by unfold k; omega
  have ho : k % 2 = 1 := by unfold k; omega
  have hn : 0 < 2 * k := by omega
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let g : ZMod p := u
  have hg : orderOf g = 6 * k := by
    unfold g
    rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  let z := g ^ 3
  let w := g ^ (2 * k)
  have hz : orderOf z = 2 * k := by
    unfold z
    rw [orderOf_pow_of_dvd (x := g) (by decide : 3 ≠ 0) (by rw [hg]; omega), hg]
    omega
  have hw : w ≠ 1 := by
    intro e
    have := orderOf_le_of_pow_eq_one hn (show g ^ (2 * k) = 1 from e)
    omega
  have ht : w ^ 3 = 1 := by
    unfold w
    rw [← pow_mul, show 2 * k * 3 = orderOf g by omega, pow_orderOf_eq_one]
  obtain ⟨d, hd, h1, h2⟩ := reduced hp hk ha hb hq h hw ht
  let S := nthRootsFinset (2 * k) w
  have hc : S.card = 2 * k := coset_card hn u.ne_zero hz
  let f := fun x : ZMod p => quadraticChar (ZMod p) ((x - 1) * (x - d))
  have hf (x : ZMod p) (hx : x ∈ S) : f x = 1 ∨ f x = -1 := by
    have he := (mem_nthRootsFinset hn w).mp hx
    have hne (y : ZMod p) (hy : y ^ (2 * k) = 1) : x - y ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      rw [e, hy] at he
      exact hw he.symm
    exact quadraticChar_dichotomy (mul_ne_zero (hne 1 (one_pow _)) (hne d hd))
  obtain ⟨b, hb', he, es⟩ := signs S f hf (coset_prod hn hd hw hc)
  rw [hc] at hb' es
  have euler (x : ZMod p) : (quadraticChar (ZMod p) x : ZMod p) = x ^ (3 * k) := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar,
      ZMod.card, show p / 2 = 3 * k by omega]
  have hd0 : d ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at hd
    exact zero_ne_one hd
  apply impossible hk ho hb' he (quadraticChar_dichotomy hd0)
  rw [← es, Int.cast_sum, euler]
  have heval (x : ZMod p) : (f x : ZMod p) = (quad d (3 * k)).eval x := by
    unfold f
    rw [euler]
    simp [quad]
  simp_rw [heval]
  exact quad_sum (by omega : 0 < k) hz ht hc h1 h2

end OMA.P_arxiv_2604_00822_R1_H2

theorem OMA.solution : OMA.R_arxiv_2604_00822_R1.H2 :=
  OMA.P_arxiv_2604_00822_R1_H2.main
