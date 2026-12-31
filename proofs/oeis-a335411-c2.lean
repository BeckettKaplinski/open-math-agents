import OMAStatements.S_oeis_a335411_c2

/-
下面的 Mann 定理证明改编自 Michaël Perreault 的 VanishingSums/Defs.lean
和 VanishingSums/Reduction.lean，只需权重不超过 6 的情形。
https://github.com/mik-tf/vanishing-sums-weight17

MIT License

Copyright (c) 2026 Michaël Perreault

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace VanishingSums

open Complex

/-- `z` is a root of unity: some positive power is `1`. -/
def IsRootOfUnity (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- A sum of roots of unity ("sorou"): a finite multiset of roots of unity, repeats allowed. -/
def IsSorou (s : Multiset ℂ) : Prop := ∀ z ∈ s, IsRootOfUnity z

/-- Minimal vanishing ([CDK, Section 2]; [Per26], Section 2): a nonempty sorou with value 0
such that no proper nonempty sub-multiset has value 0. -/
def IsMinimalVanishing (s : Multiset ℂ) : Prop :=
  IsSorou s ∧ s ≠ 0 ∧ s.sum = 0 ∧
    ∀ t : Multiset ℂ, t ≤ s → t ≠ 0 → t ≠ s → t.sum ≠ 0

open Polynomial

/-- finrank of `ℚ(ζ)` for a primitive `n`-th root `ζ` in `ℂ`. -/
theorem finrank_adjoin_prim (n : ℕ) [NeZero n] (ζ : ℂ) (h : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = n.totient := by
  rw [IntermediateField.adjoin.finrank (show IsIntegral ℚ ζ from (h.isIntegral (NeZero.pos n)).tower_top),
    ← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)),
    Polynomial.natDegree_cyclotomic]

/-- Product of coprime-order primitive roots. -/
theorem isPrimitiveRoot_mul_coprime {a b : ℕ} {x y : ℂ} (hx : IsPrimitiveRoot x a)
    (hy : IsPrimitiveRoot y b) (h : Nat.Coprime a b) : IsPrimitiveRoot (x * y) (a * b) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rwa [← hx.eq_orderOf, ← hy.eq_orderOf]), hx.eq_orderOf, hy.eq_orderOf]

/-- Relative degree: for `p` prime not dividing `m`, `ζp` has degree `p - 1` over `ℚ(ζm)`. -/
theorem natDegree_minpoly_rel (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp ζm : ℂ) (hζp : IsPrimitiveRoot ζp p) (hζm : IsPrimitiveRoot ζm m) :
    (minpoly (IntermediateField.adjoin ℚ {ζm}) ζp).natDegree = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζm} with hK
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  have hη : IsPrimitiveRoot (ζp * ζm) (p * m) := isPrimitiveRoot_mul_coprime hζp hζm hcop
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
  have hint : IsIntegral K ζp := (hζp.isIntegral hp.pos).tower_top
  set F' : IntermediateField K ℂ := IntermediateField.adjoin K {ζp} with hF'
  have h1 : Module.finrank K F' = (minpoly K ζp).natDegree := by
    rw [hF', IntermediateField.adjoin.finrank hint]
  have hmemK : ζm ∈ IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    have h' : IsPrimitiveRoot ((ζp * ζm) ^ p) (p * m / p) := hη.pow_of_dvd hp.ne_zero (dvd_mul_right _ _)
    rw [Nat.mul_div_cancel_left _ hp.pos] at h'
    obtain ⟨i, -, hi⟩ := h'.eq_pow_of_pow_eq_one hζm.pow_eq_one
    have hm' := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζp * ζm)) (p * i)
    rw [pow_mul] at hm'
    rwa [hi] at hm'
  have hmemP : ζp ∈ IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    have h' : IsPrimitiveRoot ((ζp * ζm) ^ m) (p * m / m) := hη.pow_of_dvd hm.ne' (dvd_mul_left _ _)
    rw [Nat.mul_div_cancel _ hm] at h'
    obtain ⟨i, -, hi⟩ := h'.eq_pow_of_pow_eq_one hζp.pow_eq_one
    have hm' := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζp * ζm)) (m * i)
    rw [pow_mul] at hm'
    rwa [hi] at hm'
  have h2 : F'.restrictScalars ℚ = IntermediateField.adjoin ℚ ({ζp * ζm} : Set ℂ) := by
    rw [hF']
    erw [IntermediateField.restrictScalars_adjoin_eq_sup]
    apply le_antisymm
    · apply sup_le
      · show K ≤ _
        rw [hK, IntermediateField.adjoin_simple_le_iff]
        exact hmemK
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact hmemP
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (le_sup_right (a := K.restrictScalars ℚ) (IntermediateField.mem_adjoin_simple_self ℚ ζp))
        (le_sup_left (b := IntermediateField.adjoin ℚ {ζp}) (IntermediateField.mem_adjoin_simple_self ℚ ζm))
  have h3 : Module.finrank ℚ F' = (p * m).totient := by
    have := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) h2
    rw [← finrank_adjoin_prim (p * m) _ hη]
    exact this
  have : Module.Free K F' := Module.Free.of_divisionRing K F'
  have h4 := Module.finrank_mul_finrank ℚ K F'
  rw [h3, h1, hK, finrank_adjoin_prim m ζm hζm, Nat.totient_mul hcop,
    Nat.totient_prime hp] at h4
  have : 0 < m.totient := Nat.totient_pos.2 hm
  have h5 : (minpoly K ζp).natDegree * m.totient = (p - 1) * m.totient := by
    rw [mul_comm]; exact h4
  exact Nat.eq_of_mul_eq_mul_right ‹_› h5

/-- P1 (CDK Proposition 2.3, linear-algebra core): same statement as `cdk_prop23_vanish`. -/
theorem cdk_prop23_vanish' (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (ζp ζm : ℂ) (hζp : IsPrimitiveRoot ζp p) (hζm : IsPrimitiveRoot ζm m)
    (x : Fin p → ℂ) (hx : ∀ j, x j ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ)) :
    (∑ j : Fin p, ζp ^ (j : ℕ) * x j = 0) ↔ ∀ i j, x i = x j := by
  have hgeom : ∑ j : Fin p, ζp ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ζp ^ j) p]
    exact hζp.geom_sum_eq_zero hp.one_lt
  constructor
  · intro hsum
    set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζm} with hK
    have hdeg := natDegree_minpoly_rel p m hp hpm hm ζp ζm hζp hζm
    have hsub : Algebra.adjoin ℤ ({ζm} : Set ℂ) ≤ K.toSubalgebra.restrictScalars ℤ :=
      Algebra.adjoin_le (by
        rw [Set.singleton_subset_iff]
        exact IntermediateField.mem_adjoin_simple_self ℚ ζm)
    have hxK : ∀ j, x j ∈ K := fun j => hsub (hx j)
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
    simp only [Nat.add_sub_cancel] at hdeg
    rw [Fin.sum_univ_castSucc] at hsum hgeom
    simp only [Fin.val_castSucc, Fin.val_last] at hsum hgeom
    let a : Fin n → K := fun i => ⟨x (Fin.castSucc i) - x (Fin.last n), sub_mem (hxK _) (hxK _)⟩
    let R : K[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
    have hR : Polynomial.aeval ζp R = 0 := by
      simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
      have : ∀ i : Fin n, (algebraMap K ℂ (a i)) * ζp ^ (i : ℕ)
          = ζp ^ (i : ℕ) * x (Fin.castSucc i) - ζp ^ (i : ℕ) * x (Fin.last n) := by
        intro i; simp only [a]; show (x (Fin.castSucc i) - x (Fin.last n)) * _ = _; ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : ∑ i : Fin n, ζp ^ (i : ℕ) = -ζp ^ n := by linear_combination hgeom
      have h3 : ∑ i : Fin n, ζp ^ (i : ℕ) * x (Fin.castSucc i) = - ζp ^ n * x (Fin.last n) := by
        linear_combination hsum
      rw [h3, h2]; ring
    have hRz : R = 0 := by
      by_contra hne
      have hlt : R.degree < n := by
        simpa [R] using Polynomial.degree_sum_fin_lt (fun i : Fin n => a i)
      have hle := minpoly.degree_le_of_ne_zero K ζp hne hR
      have hint : IsIntegral K ζp := (hζp.isIntegral (Nat.succ_pos n)).tower_top
      have hmd : (minpoly K ζp).degree = n := by
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
      rw [hmd] at hle
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
    have hcoef : ∀ i : Fin n, x (Fin.castSucc i) = x (Fin.last n) := by
      intro i
      have h0 : R.coeff (i : ℕ) = 0 := by rw [hRz]; simp
      have : R.coeff (i : ℕ) = a i := by
        show (Polynomial.lcoeff K (i : ℕ)) R = _
        simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          rw [if_neg (by exact fun h => hb (Fin.ext h.symm))]
        · simp
      rw [this] at h0
      have h1 : (a i : ℂ) = 0 := by rw [h0]; rfl
      simp only [a] at h1
      exact sub_eq_zero.1 h1
    have key : ∀ i : Fin (n + 1), x i = x (Fin.last n) := by
      intro i
      refine Fin.lastCases rfl (fun j => hcoef j) i
    intro i j
    rw [key i, key j]
  · intro h
    have : ∀ j : Fin p, x j = x ⟨0, hp.pos⟩ := fun j => h _ _
    simp only [this, ← Finset.sum_mul]
    rw [hgeom, zero_mul]

/-! ## P2 ingredients -/

/-- Splitting a multiset sum along any classification function. -/
theorem sum_fiber (p : ℕ) (cls : ℂ → Fin p) (s : Multiset ℂ) :
    s.sum = ∑ a : Fin p, (s.filter (fun z => cls z = a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have e1 : ∀ a : Fin p, ((z ::ₘ s).filter (fun z => cls z = a)).sum
        = (if cls z = a then z else 0) + (s.filter (fun z => cls z = a)).sum := by
      intro a; rw [Multiset.filter_cons]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Multiset.sum_cons, ← ih]
    simp

/-- Residue classes of exponents mod `p`. -/
theorem exists_cls (p : ℕ) (hp : 0 < p) (ζ : ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ∃ e : ℕ, z = ζ ^ e) :
    ∃ cls : ℂ → Fin p, ∀ z ∈ s, ∃ k : ℕ, z = ζ ^ ((cls z : ℕ) + p * k) := by
  classical
  refine ⟨fun z => if h : ∃ e : ℕ, z = ζ ^ e then ⟨(Classical.choose h) % p, Nat.mod_lt _ hp⟩
    else ⟨0, hp⟩, fun z hz => ?_⟩
  have h := hs z hz
  simp only [dif_pos h]
  refine ⟨Classical.choose h / p, ?_⟩
  rw [Nat.mod_add_div]
  exact Classical.choose_spec h

/-- Ending of Mann's argument: if every residue class sums to zero, minimality forces one class. -/
theorem core_end (n p m : ℕ) (hn : n = p * m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (cls : ℂ → Fin p) (hcls : ∀ z ∈ s, ∃ k : ℕ, z = ζ ^ ((cls z : ℕ) + p * k))
    (hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0) :
    ∀ z ∈ s, z ^ m = 1 := by
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hmin.2.1
  have hG : s.filter (fun z => cls z = cls z0) = s := by
    by_contra hne
    refine hmin.2.2.2 _ (Multiset.filter_le _ _) ?_ hne (hall _)
    intro h0
    have : z0 ∈ s.filter (fun z => cls z = cls z0) := Multiset.mem_filter.2 ⟨hz0, rfl⟩
    rw [h0] at this; simp at this
  have hcl : ∀ z ∈ s, cls z = cls z0 := fun z hz => by
    have : z ∈ s.filter (fun z => cls z = cls z0) := by rw [hG]; exact hz
    exact (Multiset.mem_filter.1 this).2
  obtain ⟨k1, hk1⟩ := hcls 1 h1
  have hpn : p ∣ n := ⟨m, hn⟩
  have h1' : n ∣ (cls 1 : ℕ) + p * k1 := (hζ.pow_eq_one_iff_dvd _).1 hk1.symm
  have : p ∣ (cls 1 : ℕ) := by
    have := (hpn.trans h1')
    exact (Nat.dvd_add_left (dvd_mul_right p k1)).1 this
  have h0 : (cls 1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt this (cls 1).2
  intro z hz
  obtain ⟨k, hk⟩ := hcls z hz
  rw [hcl z hz, ← hcl 1 h1, h0, zero_add] at hk
  rw [hk, ← pow_mul, show p * k * m = n * k by rw [hn]; ring, pow_mul, hζ.pow_eq_one, one_pow]

/-- Linear independence of `1, α, …, α^{d-1}` over `K` from the degree of the minimal polynomial. -/
theorem lin_indep_of_degree (K : IntermediateField ℚ ℂ) (α : ℂ) (hint : IsIntegral K α) (d : ℕ)
    (hdeg : (minpoly K α).natDegree = d) (c : Fin d → K)
    (h : ∑ i : Fin d, (c i : ℂ) * α ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  let R : K[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
  have hR : Polynomial.aeval α R = 0 := by
    simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    exact h
  have hRz : R = 0 := by
    by_contra hne
    have hlt : R.degree < d := by
      simpa [R] using Polynomial.degree_sum_fin_lt (fun i : Fin d => c i)
    have hle := minpoly.degree_le_of_ne_zero K α hne hR
    have hmd : (minpoly K α).degree = d := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
    rw [hmd] at hle
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
  intro i
  have h0 : R.coeff (i : ℕ) = 0 := by rw [hRz]; simp
  have : R.coeff (i : ℕ) = c i := by
    show (Polynomial.lcoeff K (i : ℕ)) R = _
    simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (by exact fun h => hb (Fin.ext h.symm))]
    · simp
  rw [this] at h0
  exact h0

/-- Case `p ∣ m`: `ζ` has degree `p` over `ℚ(ζ^p)` when `ζ` is primitive of order `p * m`. -/
theorem natDegree_minpoly_pow (p m : ℕ) (hp : p.Prime) (hpm : p ∣ m) (hm : 0 < m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p * m)) :
    (minpoly (IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ)) ζ).natDegree = p := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
  have hζp : IsPrimitiveRoot (ζ ^ p) m := by
    have h' := hζ.pow_of_dvd hp.ne_zero (dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ hp.pos] at h'
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ) with hK
  have hint : IsIntegral K ζ := (hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne _))).tower_top
  set F' : IntermediateField K ℂ := IntermediateField.adjoin K {ζ} with hF'
  have h1 : Module.finrank K F' = (minpoly K ζ).natDegree := by
    rw [hF', IntermediateField.adjoin.finrank hint]
  have h2 : F'.restrictScalars ℚ = IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    rw [hF']
    erw [IntermediateField.restrictScalars_adjoin_eq_sup]
    apply sup_eq_right.2
    show K ≤ _
    rw [hK, IntermediateField.adjoin_simple_le_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) _
  have h3 : Module.finrank ℚ F' = (p * m).totient := by
    have := congrArg (fun E : IntermediateField ℚ ℂ => Module.finrank ℚ E) h2
    rw [← finrank_adjoin_prim (p * m) _ hζ]
    exact this
  have : Module.Free K F' := Module.Free.of_divisionRing K F'
  have h4 := Module.finrank_mul_finrank ℚ K F'
  rw [h3, h1, hK, finrank_adjoin_prim m _ hζp, Nat.totient_mul_of_prime_of_dvd hp hpm] at h4
  have : 0 < m.totient := Nat.totient_pos.2 hm
  have h5 : (minpoly K ζ).natDegree * m.totient = p * m.totient := by
    rw [mul_comm]; exact h4
  exact Nat.eq_of_mul_eq_mul_right ‹_› h5

/-- If `∑ ζ^a x_a = 0` with `x_a = ∑_{z ∈ G a} z / ζ^a`, then the class sums are those of `x`. -/
theorem class_sum_eq (s : Multiset ℂ) (p : ℕ) (cls : ℂ → Fin p) (ζ : ℂ) (hζ : ζ ≠ 0) (a : Fin p) :
    ζ ^ (a : ℕ) * ((s.filter (fun z => cls z = a)).map (fun z => z / ζ ^ (a : ℕ))).sum
      = (s.filter (fun z => cls z = a)).sum := by
  have : ζ ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hζ
  rw [← Multiset.sum_map_mul_left]
  congr 1
  rw [Multiset.map_congr rfl (g := id) (fun z _ => mul_div_cancel₀ z this)]
  simp

/-- Case `p ∣ m` of Mann's argument. -/
theorem mann_caseB (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hz : ∀ z ∈ s, z ^ (p * m) = 1) : ∀ z ∈ s, z ^ m = 1 := by
  have hn0 : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm.ne'
  have : NeZero (p * m) := ⟨hn0⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p * m : ℕ) : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (p * m) := Complex.isPrimitiveRoot_exp _ hn0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hs : ∀ z ∈ s, ∃ e : ℕ, z = ζ ^ e := fun z hz' => by
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hz z hz')
    exact ⟨e, he.symm⟩
  obtain ⟨cls, hcls⟩ := exists_cls p hp.pos ζ s hs
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ ^ p} : Set ℂ) with hK
  have hint : IsIntegral K ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hn0)).tower_top
  have hmem : ∀ a : Fin p, ∀ z ∈ s.filter (fun z => cls z = a), z / ζ ^ (a : ℕ) ∈ K := by
    intro a z hzG
    obtain ⟨hzs, hza⟩ := Multiset.mem_filter.1 hzG
    obtain ⟨k, hk⟩ := hcls z hzs
    rw [hza] at hk
    rw [hk, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hζ0), pow_mul]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
  let x : Fin p → K := fun a => ⟨((s.filter (fun z => cls z = a)).map
    (fun z => z / ζ ^ (a : ℕ))).sum, multiset_sum_mem _ (by
      intro y hy
      obtain ⟨z, hzG, rfl⟩ := Multiset.mem_map.1 hy
      exact hmem a z hzG)⟩
  have hsum : ∑ a : Fin p, (x a : ℂ) * ζ ^ (a : ℕ) = 0 := by
    have h0 := hmin.2.2.1
    rw [sum_fiber p cls s] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← class_sum_eq s p cls ζ hζ0 a, mul_comm]
  have hdeg := natDegree_minpoly_pow p m hp hpm hm ζ hζ
  have hx0 := lin_indep_of_degree K ζ hint p hdeg x hsum
  have hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0 := by
    intro a
    rw [← class_sum_eq s p cls ζ hζ0 a]
    have : (x a : ℂ) = 0 := by rw [hx0 a]; rfl
    simp only [x] at this
    rw [this, mul_zero]
  exact core_end (p * m) p m rfl ζ hζ s hmin h1 cls hcls hall

set_option maxHeartbeats 1000000 in
/-- Case `p ∤ m` of Mann's argument: the prime `p` is at most the weight. -/
theorem mann_caseA (s : Multiset ℂ) (hmin : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s)
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (hz : ∀ z ∈ s, z ^ (p * m) = 1) (hno : ¬ ∀ z ∈ s, z ^ m = 1) : p ≤ Multiset.card s := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  set ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p : ℕ) : ℂ)) with hζpdef
  set ζm : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m : ℕ) : ℂ)) with hζmdef
  have hζp : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have hζm : IsPrimitiveRoot ζm m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have hζ : IsPrimitiveRoot (ζp * ζm) (p * m) := isPrimitiveRoot_mul_coprime hζp hζm hcop
  have hζp0 : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hs : ∀ z ∈ s, ∃ e : ℕ, z = (ζp * ζm) ^ e := fun z hz' => by
    have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hz z hz')
    exact ⟨e, he.symm⟩
  obtain ⟨cls, hcls⟩ := exists_cls p hp.pos (ζp * ζm) s hs
  have hmem : ∀ a : Fin p, ∀ z ∈ s.filter (fun z => cls z = a),
      z / ζp ^ (a : ℕ) ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := by
    intro a z hzG
    obtain ⟨hzs, hza⟩ := Multiset.mem_filter.1 hzG
    obtain ⟨k, hk⟩ := hcls z hzs
    rw [hza] at hk
    have : z / ζp ^ (a : ℕ) = ζm ^ ((a : ℕ) + p * k) := by
      rw [hk, mul_pow, pow_add ζp, pow_mul ζp, hζp.pow_eq_one, one_pow, mul_one,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hζp0)]
    rw [this]
    exact pow_mem (show ζm ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) from Algebra.subset_adjoin (Set.mem_singleton _)) _
  let x : Fin p → ℂ := fun a => ((s.filter (fun z => cls z = a)).map
    (fun z => z / ζp ^ (a : ℕ))).sum
  have hx : ∀ a, x a ∈ Algebra.adjoin ℤ ({ζm} : Set ℂ) := fun a =>
    multiset_sum_mem _ (by
      intro y hy
      obtain ⟨z, hzG, rfl⟩ := Multiset.mem_map.1 hy
      exact hmem a z hzG)
  have hsum : ∑ a : Fin p, ζp ^ (a : ℕ) * x a = 0 := by
    have h0 := hmin.2.2.1
    rw [sum_fiber p cls s] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun a _ => class_sum_eq s p cls ζp hζp0 a)
  have hall_eq := (cdk_prop23_vanish' p m hp hpm hm.bot_lt ζp ζm hζp hζm x hx).1 hsum
  by_contra hlt
  push Not at hlt
  have hempty : ∃ a : Fin p, s.filter (fun z => cls z = a) = 0 := by
    by_contra hne
    push Not at hne
    have hex : ∀ a : Fin p, ∃ z ∈ s, cls z = a := fun a => by
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hne a)
      exact ⟨z, Multiset.mem_filter.1 hz⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun a b hab => by
      rw [← (hf a).2, ← (hf b).2, hab]
    have h1 : p ≤ s.toFinset.card := by
      have := Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin p))) (t := s.toFinset)
        (fun a _ => by simpa using (hf a).1) (hinj.injOn)
      simpa using this
    exact absurd (h1.trans (Multiset.toFinset_card_le s)) (not_le.2 hlt)
  obtain ⟨a0, ha0⟩ := hempty
  have hx0 : ∀ a, x a = 0 := fun a => by
    rw [hall_eq a a0]
    simp [x, ha0]
  have hall : ∀ a : Fin p, (s.filter (fun z => cls z = a)).sum = 0 := by
    intro a
    rw [← class_sum_eq s p cls ζp hζp0 a]
    have := hx0 a
    simp only [x] at this
    rw [this, mul_zero]
  exact hno (core_end (p * m) p m rfl (ζp * ζm) hζ s hmin h1 cls hcls hall)

/-- P2 (Mann's reduction, CDK Lemma 2.1): same statement as `mann_reduction`. -/
theorem mann_reduction' (s : Multiset ℂ) (hs : IsMinimalVanishing s) (h1 : (1 : ℂ) ∈ s) :
    ∃ n : ℕ, Squarefree n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ Multiset.card s) ∧
      ∀ z ∈ s, z ^ n = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∀ z ∈ s, z ^ n = 1 := by
    have hroot : ∀ z ∈ s, ∃ k : ℕ, 0 < k ∧ z ^ k = 1 := hs.1
    choose! ord hord using hroot
    refine ⟨(s.map ord).prod, ?_, fun z hz => ?_⟩
    · exact Multiset.prod_pos (fun k hk => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hk
        exact (hord z hz).1)
    · obtain ⟨c, hc⟩ := Multiset.dvd_prod (Multiset.mem_map_of_mem ord hz)
      rw [hc, pow_mul, (hord z hz).2, one_pow]
  set n := Nat.find hex with hn
  have hnspec := Nat.find_spec hex
  have hmin : ∀ m, m < n → ¬ (0 < m ∧ ∀ z ∈ s, z ^ m = 1) := fun m hm => Nat.find_min hex hm
  have key : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ (n / p) ∧ p ≤ Multiset.card s := by
    intro p hp hpn
    obtain ⟨m, hm⟩ := hpn
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; exact absurd hm hnspec.1.ne'
      · exact h
    have hmlt : m < n := by
      rw [hm]; nlinarith [hp.two_le]
    have hno : ¬ ∀ z ∈ s, z ^ m = 1 := fun h => hmin m hmlt ⟨hmpos, h⟩
    have hz : ∀ z ∈ s, z ^ (p * m) = 1 := by rw [← hm]; exact hnspec.2
    have hdiv : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp.pos]
    rw [hdiv]
    by_cases hpm : p ∣ m
    · exact absurd (mann_caseB s hs h1 p m hp hmpos hpm hz) hno
    · exact ⟨hpm, mann_caseA s hs h1 p m hp hmpos hpm hz hno⟩
  refine ⟨n, ?_, fun p hp hpn => (key p hp hpn).2, hnspec.2⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have := (key p hp hpn).1
  apply this
  obtain ⟨c, hc⟩ := hpp
  have : n / p = p * c := by
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [this]; exact dvd_mul_right _ _


theorem small_dvd (n : ℕ) (hsq : Squarefree n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 6) :
    n ∣ 30 := by
  have hsub : n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.mp hp
    have h6 := h p hpr hd
    have h2 := hpr.two_le
    interval_cases p <;> first | (simp; done) | (exfalso; revert hpr; norm_num)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (by decide +kernel)

end VanishingSums

namespace OMA.S_oeis_a335411_c2

open VanishingSums Complex


/- 用以 30° 为中心的相位写共点方程。 -/
noncomputable def u : ℂ := Complex.exp (Real.pi * Complex.I / 3)

noncomputable def ray (n i : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (2 * (i : ℂ) - n) / (6 * n))

def chords (x y z : ℂ) : Prop :=
  (u*x - 1) * (u*y - 1) * (u*z - 1) = (u - x) * (u - y) * (u - z)

noncomputable def factor (n i : ℕ) : ℂ :=
  Complex.exp ((angle n i : ℂ) * I) * (2 * I)

lemma sine_form (t : ℝ) :
    Complex.exp ((t : ℂ) * I) - Complex.exp (-((t : ℂ) * I)) =
      (2 * I) * (Real.sin t : ℂ) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  ring

lemma chord_angles {n : ℕ} (hn : 0 < n) (i : ℕ) :
    u * ray n i - 1 = factor n i * (Real.sin (angle n i) : ℂ) ∧
    u - ray n i = factor n i * (Real.sin (Real.pi/3 - angle n i) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : ray n i = Complex.exp ((angle n i : ℂ)*I - (↑(Real.pi/3 - angle n i) : ℂ)*I) := by
    unfold angle ray
    congr 1
    push_cast
    field_simp
    ring
  have hu : u = Complex.exp ((angle n i : ℂ)*I + (↑(Real.pi/3 - angle n i) : ℂ)*I) := by
    unfold u
    congr 1
    push_cast
    ring
  rw [hr, hu]
  unfold factor
  constructor
  · rw [mul_assoc, ← sine_form, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring_nf
  · rw [mul_assoc, ← sine_form, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    simp only [sub_eq_add_neg]

lemma sine_to_chords {n : ℕ} (hn : 0 < n) (i j k : ℕ) :
    concurrent n i j k ↔ chords (ray n i) (ray n j) (ray n k) := by
  have hf (l : ℕ) : factor n l ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) I_ne_zero)
  have h := mul_ne_zero (mul_ne_zero (hf i) (hf j)) (hf k)
  unfold concurrent chords
  rw [(chord_angles hn i).1, (chord_angles hn j).1, (chord_angles hn k).1,
    (chord_angles hn i).2, (chord_angles hn j).2, (chord_angles hn k).2,
    ← Complex.ofReal_inj]
  simp only [Complex.ofReal_mul]
  constructor
  · intro e
    linear_combination (factor n i * factor n j * factor n k) * e
  · intro e
    apply mul_left_cancel₀ h
    linear_combination e

def balance (x y z : ℂ) := x + y + z = x*y + y*z + z*x

lemma ceva_balance (x y z : ℂ) : chords x y z ↔ balance x y z := by
  have hu : u^3 = -1 := by
    unfold u
    rw [← Complex.exp_nat_mul, show (↑(3 : ℕ) : ℂ) * (↑Real.pi * I / 3) = ↑Real.pi * I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hn : u^2 + u ≠ 0 := by
    have h : u.re = 1/2 := by
      unfold u
      rw [show (Real.pi : ℂ)*I/3 = ↑(Real.pi / 3) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    rw [show u^2 + u = u * (u+1) by ring]
    refine mul_ne_zero (Complex.exp_ne_zero _) (fun he => ?_)
    have := congrArg Complex.re he
    simp [h] at this
    norm_num at this
  unfold chords balance
  rw [← sub_eq_zero, ← sub_eq_zero (a := x + y + z),
    show (u*x - 1) * (u*y - 1) * (u*z - 1) - (u - x) * (u - y) * (u - z) =
      (u^2 + u) * (x+y+z - (x*y+y*z+z*x)) by
        linear_combination (x*y*z - 1) * hu]
  exact mul_eq_zero.trans (or_iff_right hn)


lemma pow30 {s : Multiset ℂ} (hs : IsMinimalVanishing s) (hc : s.card ≤ 6)
    {y w : ℂ} (hy : y ∈ s) (hw : w ∈ s) : w ^ 30 = y ^ 30 := by
  obtain ⟨k, hk, hyk⟩ := hs.1 y hy
  have hy0 : y ≠ 0 := fun he => by rw [he, zero_pow hk.ne'] at hyk; exact zero_ne_one hyk
  let t := s.map (fun a => y⁻¹ * a)
  have ht1 : (1 : ℂ) ∈ t := Multiset.mem_map.mpr ⟨y, hy, inv_mul_cancel₀ hy0⟩
  have hback : t.map (fun a => y * a) = s := by
    simp [t, Multiset.map_map, mul_inv_cancel_left₀ hy0]
  have mulsum (v : Multiset ℂ) (a : ℂ) :
      (v.map (fun i => a * i)).sum = a * v.sum := by
    simpa using (Multiset.sum_map_mul_left (a := a) (s := v) (f := id))
  have ht : IsMinimalVanishing t := by
    refine ⟨?_, fun h => by rw [h] at ht1; simp at ht1, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      obtain ⟨l, hl, hal⟩ := hs.1 a ha
      exact ⟨k*l, Nat.mul_pos hk hl, by
        rw [mul_pow, inv_pow, pow_mul y, hyk, one_pow, inv_one, one_mul, mul_comm k l,
          pow_mul, hal, one_pow]⟩
    · unfold t
      rw [mulsum, hs.2.2.1, mul_zero]
    · intro v hv hv0 hvt hzero
      have inj : Function.Injective (fun a : ℂ => y * a) := mul_right_injective₀ hy0
      apply hs.2.2.2 (v.map (fun a => y * a))
      · exact (Multiset.map_le_map_iff inj).mpr hv |>.trans (le_of_eq hback)
      · simpa using hv0
      · intro he
        exact hvt (le_antisymm hv ((Multiset.map_le_map_iff inj).mp (by rw [he, hback])))
      · rw [mulsum, hzero, mul_zero]
  obtain ⟨n, hn, hp, hall⟩ := mann_reduction' t ht ht1
  have h6 : t.card ≤ 6 := by simpa [t] using hc
  obtain ⟨l, hl⟩ := small_dvd n hn (fun p h hd => (hp p h hd).trans h6)
  have h := hall (y⁻¹*w) (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)
  have e : (y⁻¹ * w)^30 = 1 := by rw [hl, pow_mul, h, one_pow]
  rw [mul_pow, inv_pow] at e
  exact (inv_mul_eq_one₀ (pow_ne_zero _ hy0)).mp e |>.symm


lemma takeTerm {t s : Multiset ℂ} {a : ℂ} (h : t ≤ a ::ₘ s) :
    t ≤ s ∨ ∃ v ≤ s, t = a ::ₘ v := by
  rw [← Multiset.mem_powerset, Multiset.powerset_cons, Multiset.mem_add, Multiset.mem_map] at h
  exact h.imp Multiset.mem_powerset.mp fun ⟨v,hv,e⟩ => ⟨v,Multiset.mem_powerset.mp hv,e.symm⟩

lemma pickThree {t s : Multiset ℂ} {a b c : ℂ} (h : t ≤ a ::ₘ b ::ₘ c ::ₘ s) :
    ∃ v ≤ s, t = v ∨ t = a ::ₘ v ∨ t = b ::ₘ v ∨ t = c ::ₘ v ∨
      t = a ::ₘ b ::ₘ v ∨ t = a ::ₘ c ::ₘ v ∨ t = b ::ₘ c ::ₘ v ∨
      t = a ::ₘ b ::ₘ c ::ₘ v := by
  rcases takeTerm h with h₁ | ⟨v₁,h₁,rfl⟩ <;>
    rcases takeTerm h₁ with h₂ | ⟨v₂,h₂,rfl⟩ <;>
    rcases takeTerm h₂ with h₃ | ⟨v₃,h₃,rfl⟩ <;> exact ⟨_,h₃,by tauto⟩

noncomputable def tri (x y z : ℂ) := x ::ₘ y ::ₘ z ::ₘ (0 : Multiset ℂ)

lemma pos_pick {x y z : ℂ} (hx : 1/2 < x.re) (hy : 1/2 < y.re) (hz : 1/2 < z.re)
    {v : Multiset ℂ} (hv : v ≤ tri x y z) :
    v = 0 ∨ v.sum = x ∨ v.sum = y ∨ v.sum = z ∨ 1 < v.sum.re := by
  obtain ⟨w, hw, he⟩ := pickThree hv
  replace hw : w = 0 := by simpa using hw
  subst w
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · right; left; simp
  · right; right; left; simp
  · right; right; right; left; simp
  all_goals
    right; right; right; right
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Complex.add_re]
    linarith

def apart (x y z a : ℂ) : Prop :=
  a ≠ 0 ∧ a.re ≤ 1 ∧ x ≠ a ∧ y ≠ a ∧ z ≠ a

/- 每个正项的实部超过 1/2，故两项之和不可能等于某个单位根。
若真子和为零，在它与补集之间可选含至多一个负项的一边。
只需再排除正负两项相消的情形。 -/
set_option maxHeartbeats 1000000 in
lemma minimal6 {x y z a b c : ℂ} (hx : 1/2 < x.re) (hy : 1/2 < y.re) (hz : 1/2 < z.re)
    (ha : apart x y z a) (hb : apart x y z b) (hc : apart x y z c)
    (he : x+y+z = a+b+c)
    (hr : IsSorou ((-a) ::ₘ (-b) ::ₘ (-c) ::ₘ tri x y z)) :
    IsMinimalVanishing ((-a) ::ₘ (-b) ::ₘ (-c) ::ₘ tri x y z) := by
  have hzero (v : Multiset ℂ) (hv : v ≤ tri x y z) (h0 : v.sum = 0) : v = 0 := by
    rcases pos_pick hx hy hz hv with h|h|h|h|h
    · exact h
    all_goals
      rw [h0] at h
      norm_num at h
      all_goals first | subst x; simp at hx | subst y; simp at hy | subst z; simp at hz
      all_goals linarith
  have hne (v : Multiset ℂ) (hv : v ≤ tri x y z) (u : ℂ) (hu : apart x y z u) :
      v.sum ≠ u := by
    rintro rfl
    rcases hu with ⟨h0,h1,hx',hy',hz'⟩
    rcases pos_pick hx hy hz hv with h|h|h|h|h
    · exact h0 (by rw [h, Multiset.sum_zero])
    · exact hx' h.symm
    · exact hy' h.symm
    · exact hz' h.symm
    · exact not_lt.mpr h1 h
  refine ⟨hr, by simp, ?_, ?_⟩
  · simp only [tri, Multiset.sum_cons, Multiset.sum_zero]
    linear_combination he
  intro t ht ht0 htall hsum
  obtain ⟨v,hv,h⟩ := pickThree ht
  obtain ⟨w,hw⟩ := Multiset.le_iff_exists_add.mp hv
  have hw' : w ≤ tri x y z := by rw [hw]; exact le_add_self
  have hwv : v.sum + w.sum = a+b+c := by
    rw [← Multiset.sum_add, ← hw, ← he]
    simp [tri, add_assoc]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try simp only [Multiset.sum_cons] at hsum
  · exact ht0 (hzero _ hv hsum)
  · exact hne v hv a ha (by linear_combination hsum)
  · exact hne v hv b hb (by linear_combination hsum)
  · exact hne v hv c hc (by linear_combination hsum)
  · exact hne w hw' c hc (by linear_combination hwv - hsum)
  · exact hne w hw' b hb (by linear_combination hwv - hsum)
  · exact hne w hw' a ha (by linear_combination hwv - hsum)
  · have hw0 := hzero w hw' (by linear_combination hwv - hsum)
    apply htall
    rw [hw, hw0, add_zero]


structure Arc (x : ℂ) : Prop where
  re : 1/2 < x.re
  norm : ‖x‖ = 1
  root : IsRootOfUnity x

lemma Arc.nz {x : ℂ} (hx : Arc x) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.norm]; exact one_ne_zero)

lemma Arc.prod {x y : ℂ} (hx : Arc x) (hy : Arc y) : IsRootOfUnity (-(x*y)) := by
  obtain ⟨i,hi,ei⟩ := hx.root
  obtain ⟨j,hj,ej⟩ := hy.root
  refine ⟨2*(i*j),by positivity, ?_⟩
  rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2, pow_mul, mul_pow, pow_mul, ei, one_pow,
    mul_comm i j, pow_mul, ej, one_pow, one_mul, one_pow]

lemma apart_mul {x y z : ℂ} (hx : Arc x) (hy : Arc y) (_hz : Arc z)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hz1 : z ≠ 1) (he : balance x y z) :
    apart x y z (x*y) := by
  refine ⟨mul_ne_zero hx.nz hy.nz, ?_, ?_, ?_, ?_⟩
  · exact (re_le_norm _).trans (by rw [norm_mul, hx.norm, hy.norm, one_mul])
  · exact fun h => hy1 (mul_left_cancel₀ hx.nz (h.symm.trans (mul_one x).symm))
  · exact fun h => hx1 (mul_right_cancel₀ hy.nz (h.symm.trans (one_mul y).symm))
  · intro h
    have hp : x+y ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      rw [add_re, zero_re] at this
      linarith [hx.re, hy.re]
    apply hz1
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hp
    unfold balance at he
    rw [mul_zero]
    linear_combination h - he

lemma balance.rot {x y z : ℂ} (h : balance x y z) : balance y z x := by
  unfold balance at *
  linear_combination h

/- 无中线时，六项给出最小零和。对其中的 -xy 和 y 应用 Mann 定理。 -/
lemma off_axis {x y z : ℂ} (hx : Arc x) (hy : Arc y) (hz : Arc z)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hz1 : z ≠ 1) (he : balance x y z) :
    x^30 = 1 := by
  have hb := apart_mul hy hz hx hy1 hz1 hx1 he.rot
  have hc := apart_mul hz hx hy hz1 hx1 hy1 he.rot.rot
  have hs := minimal6 hx.re hy.re hz.re (apart_mul hx hy hz hx1 hy1 hz1 he)
    (b := y*z) (c := z*x)
    ⟨hb.1,hb.2.1,hb.2.2.2.2,hb.2.2.1,hb.2.2.2.1⟩
    ⟨hc.1,hc.2.1,hc.2.2.2.1,hc.2.2.2.2,hc.2.2.1⟩ he
    (by
      intro w hw
      simp only [tri, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [hx.prod hy, hy.prod hz, hz.prod hx, hx.root, hy.root, hz.root])
  have h := pow30 hs (by simp [tri]) (y := y) (w := -(x*y)) (by simp [tri]) (by simp)
  rw [Even.neg_pow (show Even 30 by exact ⟨15,rfl⟩), mul_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero 30 hy.nz) (h.trans (one_mul _).symm)


/- 相位的阶与射线的整数编号。 -/
lemma exp_index {n : ℕ} (hn : 0 < n) (m : ℤ) :
    Complex.exp (2 * Real.pi * I * m / (6 * n)) = 1 ↔ (6 * (n : ℤ)) ∣ m := by
  rw [Complex.exp_eq_one_iff]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d, ?_⟩
    have e : (m : ℂ) = 6 * n * (d : ℂ) := by
      apply mul_left_cancel₀ hp
      have h := (div_eq_iff (mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hn')).mp hd
      linear_combination h
    exact_mod_cast e
  · rintro ⟨d,rfl⟩
    refine ⟨d, ?_⟩
    push_cast
    field_simp

lemma ray_pow {n : ℕ} (hn : 0 < n) (i k : ℕ) :
    ray n i ^ k = 1 ↔ (6 * (n : ℤ)) ∣ k * (2 * (i : ℤ) - n) := by
  unfold ray
  rw [← Complex.exp_nat_mul, ← exp_index hn]
  push_cast
  ring_nf

lemma ray_arc {n i : ℕ} (hi : 0 < i) (hin : i < n) : Arc (ray n i) := by
  have hn := hi.trans hin
  have h : ray n i ^ (6*n) = 1 := by rw [ray_pow hn]; push_cast; exact dvd_mul_right _ _
  refine ⟨?_, Complex.norm_eq_one_of_pow_eq_one h (by omega), 6*n, by omega, h⟩
  let t : ℝ := 2 * Real.pi * (2*i - (n : ℝ)) / (6*n)
  have e : ray n i = Complex.exp ((t : ℂ) * I) := by
    unfold ray t
    push_cast
    ring_nf
  rw [e, exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hin' : (i : ℝ) < n := by exact_mod_cast hin
  have ht : |t| < Real.pi / 3 := by
    rw [abs_lt]
    unfold t
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos Real.pi_pos hi']
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hin' Real.pi_pos]
  exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ht

lemma ray_mid {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    ray n i = 1 ↔ 2*i = n := by
  have h := ray_pow (hi.trans hin) i 1
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [h]
  constructor
  · rintro ⟨d,e⟩
    rcases lt_trichotomy d 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show (0 : ℤ) ≤ 6*n by omega)
      omega
    · rw [h, mul_zero] at e; omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show (0 : ℤ) ≤ 6*n by omega)
      omega
  · intro h; rw [show 2 * (i : ℤ) - n = 0 by omega]; exact dvd_zero _

lemma ray_inv {n i j : ℕ} (hi : 0 < i) (hin : i < n) (hj : 0 < j) (hjn : j < n) :
    ray n i * ray n j = 1 ↔ i+j = n := by
  unfold ray
  rw [← Complex.exp_add]
  have e : 2 * (Real.pi : ℂ) * I * (2*i-(n : ℂ)) / (6*n) +
      2 * (Real.pi : ℂ) * I * (2*j-(n : ℂ)) / (6*n) =
      2 * (Real.pi : ℂ) * I * ((↑(2*i+2*j-2*(n : ℤ)) : ℂ)) / (6*n) := by
    push_cast; ring
  rw [e, exp_index (hi.trans hin)]
  constructor
  · rintro ⟨d,e'⟩
    rcases lt_trichotomy d 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show (0 : ℤ) ≤ 6*n by omega)
      omega
    · rw [h, mul_zero] at e'; omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show (0 : ℤ) ≤ 6*n by omega)
      omega
  · intro h; rw [show 2*i+2*j-2*(n : ℤ) = 0 by omega]; exact dvd_zero _


lemma ray_grid {n i : ℕ} (hi : 0 < i) (hin : i < n) (h : ray n i ^ 30 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < 10 ∧ 10*i = n*d := by
  obtain ⟨a,ha⟩ := (ray_pow (hi.trans hin) i 30).mp h
  push_cast at ha
  have e : 10 * (i : ℤ) = (n : ℤ) * (a+5) := by linarith
  have hn : (0 : ℤ) < n := by omega
  have hl : 0 < a + 5 := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [← e]; omega
  have hr : a + 5 < 10 := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [← e]; omega
  exact ⟨(a+5).toNat, by omega, by omega, by exact_mod_cast
    (show 10 * (i : ℤ) = (n : ℤ) * ((a+5).toNat : ℤ) by rw [Int.toNat_of_nonneg hl.le, e])⟩

/- 把整系数多项式的零点关系从原始三十次单位根转移到模 151 的 23。
这里只用必要条件，保留的两类解在复数域另行验证。 -/
lemma transfer {w : ℂ} (hw : IsPrimitiveRoot w 30) (p : Polynomial ℤ)
    (h : Polynomial.aeval w p = 0) :
    Polynomial.aeval (23 : ZMod 151) p = 0 := by
  let : Fact (Nat.Prime 151) := ⟨by decide⟩
  let : NeZero ((30 : ℕ) : ZMod 151) := ⟨by decide⟩
  have hr : IsPrimitiveRoot (23 : ZMod 151) 30 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
    intro l h₁ h₂
    interval_cases l <;> decide +kernel
  have hd := minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by norm_num)) h
  rw [← Polynomial.cyclotomic_eq_minpoly hw (by decide)] at hd
  obtain ⟨q,rfl⟩ := hd
  rw [map_mul]
  have he : Polynomial.aeval (23 : ZMod 151) (Polynomial.cyclotomic 30 ℤ) = 0 := by
    change Polynomial.eval₂ (Int.castRingHom (ZMod 151)) _ _ = _
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic_int]
    exact Polynomial.isRoot_cyclotomic_iff.mpr hr
  rw [he, zero_mul]


noncomputable def root30 := Complex.exp (2 * Real.pi * I / 30)

lemma prim30 : IsPrimitiveRoot root30 30 := by
  simpa [root30] using Complex.isPrimitiveRoot_exp 30 (by decide)

lemma scaled {n i d : ℕ} (hn : 0 < n) (hd : 10*i = n*d) :
    root30^5 * ray n i = root30^d := by
  unfold root30 ray
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have e : 10 * (i : ℂ) = n * (d : ℂ) := by exact_mod_cast hd
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  linear_combination 6 * e

abbrev gridEq {R : Type} [CommRing R] (w : R) (a b c : ℕ) : Prop :=
  w^(a+5) + w^(b+5) + w^(c+5) = w^(a+b) + w^(b+c) + w^(c+a)

lemma on_grid {n i j k a b c : ℕ} (hn : 0 < n)
    (ha : 10 * i = n*a) (hb : 10*j = n*b) (hc : 10*k = n*c) :
    balance (ray n i) (ray n j) (ray n k) ↔ gridEq root30 a b c := by
  unfold balance gridEq
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
    ← scaled hn ha, ← scaled hn hb, ← scaled hn hc]
  have h0 : root30 ^ 10 ≠ 0 := pow_ne_zero _ (prim30.ne_zero (by decide))
  constructor
  · intro e; linear_combination root30^10 * e
  · intro e
    apply mul_left_cancel₀ h0
    linear_combination e

lemma grid_transfer {a b c : ℕ} (he : gridEq root30 a b c) :
    gridEq (23 : ZMod 151) a b c := by
  let p : Polynomial ℤ := Polynomial.X^(a+5) + Polynomial.X^(b+5) + Polynomial.X^(c+5) -
    (Polynomial.X^(a+b) + Polynomial.X^(b+c) + Polynomial.X^(c+a))
  have hp : Polynomial.aeval root30 p = 0 := by
    simpa [p, sub_eq_zero, gridEq] using he
  simpa [p, sub_eq_zero, gridEq] using transfer prim30 p hp

abbrev exceptional (d i j k : ℕ) : Prop :=
  (i = 1*d ∧ j = 7*d ∧ k = 8*d) ∨
  (i = 1*d ∧ j = 8*d ∧ k = 7*d) ∨
  (i = 7*d ∧ j = 1*d ∧ k = 8*d) ∨
  (i = 7*d ∧ j = 8*d ∧ k = 1*d) ∨
  (i = 8*d ∧ j = 1*d ∧ k = 7*d) ∨
  (i = 8*d ∧ j = 7*d ∧ k = 1*d) ∨
  (i = 2*d ∧ j = 3*d ∧ k = 9*d) ∨
  (i = 2*d ∧ j = 9*d ∧ k = 3*d) ∨
  (i = 3*d ∧ j = 2*d ∧ k = 9*d) ∨
  (i = 3*d ∧ j = 9*d ∧ k = 2*d) ∨
  (i = 9*d ∧ j = 2*d ∧ k = 3*d) ∨
  (i = 9*d ∧ j = 3*d ∧ k = 2*d)

abbrev residueEq (a b c : ℕ) : Prop :=
  (23^(a+5) + 23^(b+5) + 23^(c+5)) % 151 = (23^(a+b) + 23^(b+c) + 23^(c+a)) % 151

lemma grid_mod {a b c : ℕ} (h : gridEq root30 a b c) : residueEq a b c := by
  have hz : (((23^(a+5) + 23^(b+5) + 23^(c+5) : ℕ)) : ZMod 151) =
      (((23^(a+b) + 23^(b+c) + 23^(c+a) : ℕ)) : ZMod 151) := by
    push_cast
    exact grid_transfer h
  simpa only [ZMod.val_natCast, residueEq] using congrArg ZMod.val hz

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
lemma grid_check : ∀ a b c : Fin 10,
    0 < a.val → 0 < b.val → 0 < c.val →
    a.val ≠ 5 → b.val ≠ 5 → c.val ≠ 5 →
    residueEq a.val b.val c.val → exceptional 1 a.val b.val c.val := by
  unfold residueEq exceptional
  decide +kernel

lemma special :
    1 + root30^6 + root30^7 - root30^2 - root30^3 - root30^9 = 0 := by
  have hm : root30^15 = -1 := by
    have h := prim30.pow_eq_one
    have he : root30^15 ≠ 1 := fun e => (by decide : ¬30 ∣ 15)
      ((prim30.pow_eq_one_iff_dvd 15).mp e)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_zero]
    linear_combination h
  have hn (d : ℕ) (hd : ¬30 ∣ d*2) : root30^d + 1 ≠ 0 := by
    intro e
    apply hd
    apply (prim30.pow_eq_one_iff_dvd _).mp
    rw [pow_mul, show root30^d = -1 by linear_combination e]
    norm_num
  have ht : root30^10 - root30^5 + 1 = 0 := by
    apply mul_left_cancel₀ (hn 5 (by decide))
    rw [mul_zero]
    linear_combination hm
  have hq : root30^2 - root30 + 1 ≠ 0 := by
    intro e
    apply hn 3 (by decide)
    linear_combination (root30+1) * e
  apply mul_left_cancel₀ hq
  rw [mul_zero]
  linear_combination (1-root30) * ht


set_option maxHeartbeats 1000000 in
lemma exceptional_grid {a b c : ℕ} (h : exceptional 1 a b c) : gridEq root30 a b c := by
  simp only [exceptional, mul_one] at h
  unfold gridEq
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    first | (linear_combination root30^6 * special) |
            (linear_combination -root30^5 * special)

set_option maxHeartbeats 1000000 in
lemma scale_exceptional {n a b c i j k : ℕ} (h : exceptional 1 a b c)
    (ha : 10*i = n*a) (hb : 10*j = n*b) (hc : 10*k = n*c) :
    10 ∣ n ∧ exceptional (n/10) i j k := by
  simp only [exceptional, mul_one] at h
  have hd : 10 ∣ n := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have scale (u v : ℕ) (e : 10*u = n*v) : u = v*(n/10) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 10 by decide)
    rw [e, mul_left_comm 10, Nat.mul_div_cancel' hd, mul_comm]
  refine ⟨hd, ?_⟩
  rw [scale _ _ ha, scale _ _ hb, scale _ _ hc]
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [exceptional]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
lemma valid_exceptional {n i j k : ℕ} (hn : 0 < n)
    (hd : 10 ∣ n) (h : exceptional (n/10) i j k) :
    balance (ray n i) (ray n j) (ray n k) := by
  have aux (a b c : ℕ) (he : exceptional 1 a b c) :
      balance (ray n (a*(n/10))) (ray n (b*(n/10))) (ray n (c*(n/10))) := by
    have eq (x : ℕ) : 10 * (x * (n/10)) = n*x := by
      rw [mul_left_comm, Nat.mul_div_cancel' hd, mul_comm]
    exact (on_grid hn (eq a) (eq b) (eq c)).mpr (exceptional_grid he)
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> apply aux <;> unfold exceptional <;> decide

abbrev axial (n i j k : ℕ) : Prop :=
  (2*i = n ∧ j+k = n) ∨ (2*j = n ∧ k+i = n) ∨ (2*k = n ∧ i+j = n)

lemma mid_balance {n i j k : ℕ} (hi : ray n i = 1)
    (hj : 0 < j) (hjn : j < n) (hk : 0 < k) (hkn : k < n) :
    balance (ray n i) (ray n j) (ray n k) ↔ j+k = n := by
  unfold balance
  rw [hi, ← ray_inv hj hjn hk hkn]
  constructor <;> intro h <;> linear_combination -h

lemma classify {n i j k : ℕ} (hi : 0 < i) (hin : i < n)
    (hj : 0 < j) (hjn : j < n) (hk : 0 < k) (hkn : k < n) :
    concurrent n i j k ↔
      axial n i j k ∨ (10 ∣ n ∧ exceptional (n/10) i j k) := by
  rw [sine_to_chords (hi.trans hin), ceva_balance]
  constructor
  · intro he
    by_cases h₁ : ray n i = 1
    · exact .inl (.inl ⟨(ray_mid hi hin).mp h₁, (mid_balance h₁ hj hjn hk hkn).mp he⟩)
    by_cases h₂ : ray n j = 1
    · exact .inl (.inr (.inl ⟨(ray_mid hj hjn).mp h₂, (mid_balance h₂ hk hkn hi hin).mp he.rot⟩))
    by_cases h₃ : ray n k = 1
    · exact .inl (.inr (.inr ⟨(ray_mid hk hkn).mp h₃, (mid_balance h₃ hi hin hj hjn).mp he.rot.rot⟩))
    have ai := ray_arc hi hin
    have aj := ray_arc hj hjn
    have ak := ray_arc hk hkn
    obtain ⟨a,ha,ha',ea⟩ := ray_grid hi hin (off_axis ai aj ak h₁ h₂ h₃ he)
    obtain ⟨b,hb,hb',eb⟩ := ray_grid hj hjn (off_axis aj ak ai h₂ h₃ h₁ he.rot)
    obtain ⟨c,hc,hc',ec⟩ := ray_grid hk hkn (off_axis ak ai aj h₃ h₁ h₂ he.rot.rot)
    have ex := grid_mod ((on_grid (hi.trans hin) ea eb ec).mp he)
    right
    apply scale_exceptional _ ea eb ec
    refine grid_check ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨c,hc'⟩ ha hb hc ?_ ?_ ?_ ex
    · intro ee; change a = 5 at ee; rw [ee] at ea; exact h₁ ((ray_mid hi hin).mpr (by omega))
    · intro ee; change b = 5 at ee; rw [ee] at eb; exact h₂ ((ray_mid hj hjn).mpr (by omega))
    · intro ee; change c = 5 at ee; rw [ee] at ec; exact h₃ ((ray_mid hk hkn).mpr (by omega))
  · rintro ((⟨h,e⟩|⟨h,e⟩|⟨h,e⟩)|⟨hd,h⟩)
    · exact (mid_balance ((ray_mid hi hin).mpr h) hj hjn hk hkn).mpr e
    · exact ((mid_balance ((ray_mid hj hjn).mpr h) hk hkn hi hin).mpr e).rot.rot
    · exact ((mid_balance ((ray_mid hk hkn).mpr h) hi hin hj hjn).mpr e).rot
    · exact valid_exceptional (hi.trans hin) hd h


/- 计数时把中心交点分配给第一条中线，另外两条中线各去掉一次中心。 -/
open Finset

def lineA (n : ℕ) := (Ioo 0 n).image fun j => (n/2,j,n-j)
def lineB (n : ℕ) := ((Ioo 0 n).erase (n/2)).image fun k => (n-k,n/2,k)
def lineC (n : ℕ) := ((Ioo 0 n).erase (n/2)).image fun i => (i,n-i,n/2)

def inside (n i j k : ℕ) : Prop := 0 < i ∧ i < n ∧ 0 < j ∧ j < n ∧ 0 < k ∧ k < n

lemma inA {n i j k : ℕ} (h : 2 ∣ n) :
    (i,j,k) ∈ lineA n ↔ inside n i j k ∧ 2*i = n ∧ j+k = n := by
  simp only [lineA, mem_image, mem_Ioo, Prod.mk.injEq, inside]
  constructor
  · rintro ⟨v, hv⟩; omega
  · intro; exact ⟨j,by omega⟩

lemma inB {n i j k : ℕ} (h : 2 ∣ n) :
    (i,j,k) ∈ lineB n ↔ inside n i j k ∧ 2*j = n ∧ k+i = n ∧ 2*k ≠ n := by
  simp only [lineB, mem_image, mem_erase, mem_Ioo, Prod.mk.injEq, inside]
  constructor
  · rintro ⟨v, hv⟩; omega
  · intro; exact ⟨k,by omega⟩

lemma inC {n i j k : ℕ} (h : 2 ∣ n) :
    (i,j,k) ∈ lineC n ↔ inside n i j k ∧ 2*k = n ∧ i+j = n ∧ 2*i ≠ n := by
  simp only [lineC, mem_image, mem_erase, mem_Ioo, Prod.mk.injEq, inside]
  constructor
  · rintro ⟨v, hv⟩; omega
  · intro; exact ⟨i,by omega⟩

def axes (n : ℕ) := if 2 ∣ n then lineA n ∪ lineB n ∪ lineC n else ∅

lemma mem_axes {n i j k : ℕ} :
    (i,j,k) ∈ axes n ↔ inside n i j k ∧ axial n i j k := by
  unfold axes axial
  split
  next h =>
    rw [mem_union, mem_union, inA h, inB h, inC h]
    unfold inside; omega
  next h =>
    simp only [notMem_empty, false_iff]; omega

lemma count_axes {n : ℕ} (hn : 0 < n) :
    ((axes n).card : ℤ) = if 2 ∣ n then 3 * (n : ℤ) - 5 else 0 := by
  unfold axes
  split
  next h =>
    have hab : Disjoint (lineA n) (lineB n) := by
      rw [disjoint_left]
      rintro ⟨i,j,k⟩
      rw [inA h, inB h]; omega
    have hc : Disjoint (lineA n ∪ lineB n) (lineC n) := by
      rw [disjoint_left]
      rintro ⟨i,j,k⟩
      rw [mem_union,inA h,inB h,inC h]; omega
    have hm : n/2 ∈ Ioo 0 n := mem_Ioo.mpr (by omega)
    have ea : (lineA n).card = n-1 := by
      unfold lineA
      rw [card_image_of_injective _ (fun i j e => congrArg (fun t => t.2.1) e), Nat.card_Ioo]
      omega
    have eb : (lineB n).card = n-2 := by
      unfold lineB
      rw [card_image_of_injective _ (fun i j e => congrArg (fun t => t.2.2) e),
        card_erase_of_mem hm, Nat.card_Ioo]
      omega
    have ec : (lineC n).card = n-2 := by
      unfold lineC
      rw [card_image_of_injective _ (fun i j e => congrArg (fun t => t.1) e),
        card_erase_of_mem hm, Nat.card_Ioo]
      omega
    rw [card_union_of_disjoint hc, card_union_of_disjoint hab, ea, eb, ec]
    omega
  next => simp


def units10 : Finset (ℕ × ℕ × ℕ) :=
  {(1,7,8),
   (1,8,7),
   (7,1,8),
   (7,8,1),
   (8,1,7),
   (8,7,1),
   (2,3,9),
   (2,9,3),
   (3,2,9),
   (3,9,2),
   (9,2,3),
   (9,3,2)}

def extras (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 10 ∣ n then units10.image fun t => (t.1*(n/10),t.2.1*(n/10),t.2.2*(n/10)) else ∅

lemma mem_extras {n i j k : ℕ} :
    (i,j,k) ∈ extras n ↔ 10 ∣ n ∧ exceptional (n/10) i j k := by
  unfold extras
  split
  next h =>
    simp only [units10, image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq,
      h, true_and, exceptional]
  next h => simp [h]

lemma count_extras {n : ℕ} (hn : 0 < n) :
    ((extras n).card : ℤ) = if 10 ∣ n then 12 else 0 := by
  unfold extras
  split
  next h =>
    have hd : 0 < n/10 := by omega
    have he : units10.card = 12 := by decide
    rw [card_image_of_injective, he]; norm_num
    rintro ⟨a,b,c⟩ ⟨i,j,k⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_right hd e.1, Nat.eq_of_mul_eq_mul_right hd e.2.1,
      Nat.eq_of_mul_eq_mul_right hd e.2.2⟩
  next => simp

set_option maxHeartbeats 1000000 in
lemma extra_inside {n i j k : ℕ} (hn : 0 < n) (h : (i,j,k) ∈ extras n) :
    inside n i j k ∧ ¬axial n i j k := by
  rw [mem_extras] at h
  unfold inside axial
  obtain ⟨hd,h⟩ := h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

lemma count_triples {n : ℕ} (hn : 0 < n) :
    ((triples n).card : ℤ) = (if 2 ∣ n then 3 * (n : ℤ) - 5 else 0) +
    (if 10 ∣ n then 12 else 0) := by
  have hd : Disjoint (axes n) (extras n) := by
    rw [disjoint_left]
    rintro ⟨i,j,k⟩ ha hb
    exact (extra_inside hn hb).2 (mem_axes.mp ha).2
  have he : triples n = axes n ∪ extras n := by
    ext ⟨i,j,k⟩
    simp only [triples, mem_filter, mem_product, mem_Ioo, mem_union, mem_axes]
    constructor
    · rintro ⟨⟨⟨hi,hin⟩,⟨hj,hjn⟩,hk,hkn⟩,h⟩
      rcases (classify hi hin hj hjn hk hkn).mp h with h|h
      · exact .inl ⟨⟨hi,hin,hj,hjn,hk,hkn⟩, h⟩
      · exact .inr (mem_extras.mpr h)
    · rintro (⟨⟨hi,hin,hj,hjn,hk,hkn⟩,h⟩|h)
      · exact ⟨⟨⟨hi,hin⟩,⟨hj,hjn⟩,hk,hkn⟩, (classify hi hin hj hjn hk hkn).mpr (.inl h)⟩
      · obtain ⟨hi,hin,hj,hjn,hk,hkn⟩ := (extra_inside hn h).1
        exact ⟨⟨⟨hi,hin⟩,⟨hj,hjn⟩,hk,hkn⟩,
          (classify hi hin hj hjn hk hkn).mpr (.inr (mem_extras.mp h))⟩
  rw [he, card_union_of_disjoint hd, Nat.cast_add, count_axes hn, count_extras hn]


/- 从几何计数得到显式公式，再求十步差分。 -/
def value (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    3 * (n : ℤ) + 3 * ((n : ℤ) - 1)^2 -
      2 * ((if 2 ∣ n then 3 * (n : ℤ) - 5 else 0) + (if 10 ∣ n then 12 else 0))

lemma a_value (n : ℕ) : a n = value n := by
  by_cases hn : n = 0
  · simp [a, value, hn]
  · simp only [a, value, if_neg hn, count_triples (Nat.pos_of_ne_zero hn)]

lemma step10 (n : ℕ) (hn : 0 < n) :
    a (n+10) - a n = 60 * (n : ℤ) + 270 - (if 2 ∣ n then 60 else 0) := by
  rw [a_value, a_value]
  unfold value
  simp only [if_neg (by omega : n+10 ≠ 0), if_neg hn.ne',
    show (2 ∣ n+10) = (2 ∣ n) by apply propext; omega,
    show (10 ∣ n+10) = (10 ∣ n) by apply propext; omega]
  push_cast
  split <;> ring

lemma step12 (n : ℕ) (hn : 0 < n) :
    a (n+12) - a (n+2) - (a (n+10) - a n) = 120 := by
  rw [show n+12 = n+2+10 by omega, step10 _ (by omega), step10 _ hn]
  simp only [show (2 ∣ n+2) = (2 ∣ n) by apply propext; omega]
  push_cast
  ring

lemma recurrence (n : ℕ) (hn : 13 < n) :
    a n = a (n-1) + a (n-2) - a (n-3) + a (n-10) - a (n-11) - a (n-12) + a (n-13) := by
  have h := step12 (n-12) (by omega)
  have g := step12 (n-13) (by omega)
  rw [show n-12+12 = n by omega, show n-12+2 = n-10 by omega,
    show n-12+10 = n-2 by omega] at h
  rw [show n-13+12 = n-1 by omega, show n-13+2 = n-11 by omega,
    show n-13+10 = n-3 by omega] at g
  linear_combination h - g

end OMA.S_oeis_a335411_c2

open OMA.S_oeis_a335411_c2 PowerSeries

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335411_c2.main := by
  refine ⟨recurrence, ?_⟩
  have den : ((1-X)^3 * (1+X)^2 * (1-X+X^2-X^3+X^4) * (1+X+X^2+X^3+X^4) :
      PowerSeries ℤ) = 1-X^1-X^2+X^3-X^10+X^11+X^12-X^13 := by ring
  have num : (X * (3 + 4*X + 11*X^2 + 24*X^4 + 24*X^6 + 24*X^8 - 24*X^9 +
      45*X^10 + 20*X^11 - 11*X^12) : PowerSeries ℤ) =
      C 3 * X^1 + C 4 * X^2 + C 11 * X^3 + C 24 * X^5 + C 24 * X^7 +
      C 24 * X^9 - C 24 * X^10 + C 45 * X^11 + C 20 * X^12 - C 11 * X^13 := by
    simp only [map_ofNat]
    ring
  rw [den, num]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
    coeff_C]
  by_cases hn : 13 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linear_combination recurrence n hn
  · simp only [a_value]
    interval_cases n <;> decide +kernel

