import OMAStatements.S_mo_300271_c2

open OMA.S_mo_300271_c2
open Matrix
open scoped MatrixGroups

namespace Mo300271c2

/-- The congruence subgroup `Γ^0(d) = {g : d ∣ g₀₁}`. -/
def H0 (d : ℤ) : Subgroup SL(2, ℤ) where
  carrier := {g | d ∣ (g : M) 0 1}
  mul_mem' := by
    intro g h hg hh
    have hg' : d ∣ (g : M) 0 1 := hg
    have hh' : d ∣ (h : M) 0 1 := hh
    show d ∣ ((g * h : SL(2, ℤ)) : M) 0 1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hh' _) (dvd_mul_of_dvd_left hg' _)
  one_mem' := by
    show d ∣ ((1 : SL(2, ℤ)) : M) 0 1
    simp
  inv_mem' := by
    intro g hg
    have hg' : d ∣ (g : M) 0 1 := hg
    show d ∣ ((g⁻¹ : SL(2, ℤ)) : M) 0 1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using hg'

/-- The set `M_{n,d}`. -/
def Xset (n d : ℤ) : Set M :=
  {A | primitive A ∧ A.det = n ∧ d ∣ A 0 1 ∧
    ∃ r α β : ℤ, 0 < r ∧ A 0 0 = r * α ∧ A 1 0 = r * β ∧
      IsCoprime α β ∧ IsCoprime α d}

theorem primitive_mul (g : SL(2, ℤ)) (A : M) (hA : primitive A) :
    primitive ((g : M) * A) := by
  intro a ha
  apply hA a
  intro i j
  have h : A = ((g⁻¹ : SL(2, ℤ)) : M) * ((g : M) * A) := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
    simp
  rw [h, Matrix.mul_apply]
  exact Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left (ha k j) _)

theorem gcd_of_primitive (r s t : ℤ) (h : primitive !![r, s; 0, t]) :
    Int.gcd ((Int.gcd r t : ℕ) : ℤ) s = 1 := by
  have h1 : ((Int.gcd ((Int.gcd r t : ℕ) : ℤ) s : ℕ) : ℤ) ∣ ((Int.gcd r t : ℕ) : ℤ) :=
    Int.gcd_dvd_left ..
  have h2 : ((Int.gcd ((Int.gcd r t : ℕ) : ℤ) s : ℕ) : ℤ) ∣ s := Int.gcd_dvd_right ..
  have h3 : ((Int.gcd r t : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left ..
  have h4 : ((Int.gcd r t : ℕ) : ℤ) ∣ t := Int.gcd_dvd_right ..
  have h5 := dvd_trans h1 h3
  have h6 := dvd_trans h1 h4
  have hu := h ((Int.gcd ((Int.gcd r t : ℕ) : ℤ) s : ℕ) : ℤ) (by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h5
    · simpa using h2
    · simp
    · simpa using h6)
  rcases Int.isUnit_iff.mp hu with h7 | h7
  · exact_mod_cast h7
  · omega

theorem primitive_of_gcd (r s t : ℤ) (h : Int.gcd ((Int.gcd r t : ℕ) : ℤ) s = 1) :
    primitive !![r, s; 0, t] := by
  intro a ha
  have hr : a ∣ r := by simpa using ha 0 0
  have hs : a ∣ s := by simpa using ha 0 1
  have ht : a ∣ t := by simpa using ha 1 1
  have h1 : a ∣ ((Int.gcd ((Int.gcd r t : ℕ) : ℤ) s : ℕ) : ℤ) :=
    Int.dvd_coe_gcd (Int.dvd_coe_gcd hr ht) hs
  rw [h] at h1
  exact isUnit_of_dvd_one (by simpa using h1)

theorem reps_sub (n d : ℤ) : representatives n d ⊆ Xset n d := by
  rintro A ⟨r, s, t, rfl, hr, hrt, hg, hds, hs0, hst⟩
  rw [Xset, Set.mem_setOf_eq]
  refine ⟨primitive_of_gcd r s t hg, ?_, ?_, r, 1, 0, hr, ?_, ?_, isCoprime_one_left,
    isCoprime_one_left⟩
  · rw [Matrix.det_fin_two_of]
    linarith
  · simpa using hds
  · simp
  · simp

theorem stable (n d : ℤ) (A : M) (hA : A ∈ Xset n d) (g : SL(2, ℤ)) (hg : g ∈ H0 d) :
    (g : M) * A ∈ Xset n d := by
  obtain ⟨hprim, hdet, hdA, r, α, β, hr, h00, h10, hαβ, hαd⟩ := hA
  have hgd : d ∣ (g : M) 0 1 := hg
  have hg1 : (g : M) 0 0 * (g : M) 1 1 - (g : M) 0 1 * (g : M) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at h
    exact h
  obtain ⟨k, hk⟩ := hgd
  rw [Xset, Set.mem_setOf_eq]
  refine ⟨primitive_mul g A hprim, ?_, ?_, r, (g : M) 0 0 * α + (g : M) 0 1 * β,
    (g : M) 1 0 * α + (g : M) 1 1 * β, hr, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul]
    exact hdet
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_left ⟨k, hk⟩ _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    ring
  · obtain ⟨u, v, huv⟩ := hαβ
    refine ⟨u * (g : M) 1 1 - v * (g : M) 1 0, v * (g : M) 0 0 - u * (g : M) 0 1, ?_⟩
    linear_combination (u * α + v * β) * hg1 + huv
  · have h1 : IsCoprime ((g : M) 0 0) d :=
      ⟨(g : M) 1 1, -(k * (g : M) 1 0), by rw [hk] at hg1; linear_combination hg1⟩
    have h2 : IsCoprime ((g : M) 0 0 * α) d := h1.mul_left hαd
    have h3 := h2.add_mul_left_left (k * β)
    have e : (g : M) 0 0 * α + (g : M) 0 1 * β = (g : M) 0 0 * α + d * (k * β) := by
      rw [hk]; ring
    rw [e]
    exact h3

theorem exists_rep (n d : ℤ) (hn : 0 < n) (hd : 0 < d) (A : M) (hA : A ∈ Xset n d) :
    ∃ g : SL(2, ℤ), g ∈ H0 d ∧ (g : M) * A ∈ representatives n d := by
  obtain ⟨hprim, hdet, hdA, r, α, β, hr, h00, h10, hαβ, hαd⟩ := hA
  obtain ⟨u, v, huv⟩ := hαβ
  obtain ⟨p, q, hpq⟩ := hαd
  obtain ⟨a, b, hab, hdb⟩ : ∃ a b : ℤ, a * α + b * β = 1 ∧ d ∣ b :=
    ⟨u + v * p * β, v * (q * d), by linear_combination huv + v * β * hpq, ⟨v * q, by ring⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = α * A 1 1 - β * A 0 1 := ⟨_, rfl⟩
  have hrt : r * t = n := by
    rw [Matrix.det_fin_two] at hdet
    rw [ht]
    linear_combination hdet - A 1 1 * h00 + A 0 1 * h10
  have htpos : 0 < t := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hdt : 0 < d * t := mul_pos hd htpos
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℤ, s0 = a * A 0 1 + b * A 1 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = s0 / (d * t) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a' = a + d * m * β := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b' = b - d * m * α := ⟨_, rfl⟩
  have hab' : a' * α + b' * β = 1 := by
    rw [ha', hb']
    linear_combination hab
  let g : SL(2, ℤ) := ⟨!![a', b'; -β, α], by
    rw [Matrix.det_fin_two_of]
    linear_combination hab'⟩
  have hgM : (g : M) = !![a', b'; -β, α] := rfl
  have e00 : a' * A 0 0 + b' * A 1 0 = r := by
    linear_combination r * hab' + a' * h00 + b' * h10
  have e01 : a' * A 0 1 + b' * A 1 1 = s0 - d * m * t := by
    linear_combination A 0 1 * ha' + A 1 1 * hb' - hs0 + d * m * ht
  have e10 : -β * A 0 0 + α * A 1 0 = 0 := by
    linear_combination (-β) * h00 + α * h10
  have e11 : -β * A 0 1 + α * A 1 1 = t := by
    linear_combination (-1 : ℤ) * ht
  have hR : (g : M) * A = !![r, s0 - d * m * t; 0, t] := by
    rw [hgM]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e01
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e11
  have hmod : s0 - d * m * t = s0 % (d * t) := by
    rw [Int.emod_def, hm]
    ring
  have hp : primitive !![r, s0 - d * m * t; 0, t] := by
    rw [← hR]
    exact primitive_mul g A hprim
  refine ⟨g, ?_, ?_⟩
  · show d ∣ (g : M) 0 1
    rw [hgM]
    show d ∣ b'
    rw [hb']
    exact dvd_sub hdb ((dvd_mul_right d m).mul_right α)
  · rw [hR, representatives, Set.mem_setOf_eq]
    refine ⟨r, s0 - d * m * t, t, rfl, hr, hrt, gcd_of_primitive r _ t hp, ?_, ?_, ?_⟩
    · rw [hs0]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_left hdb _))
        ((dvd_mul_right d m).mul_right t)
    · rw [hmod]
      exact Int.emod_nonneg _ (ne_of_gt hdt)
    · rw [hmod]
      exact Int.emod_lt_of_pos _ hdt

theorem unique_rep (n d : ℤ) (hn : 0 < n) (hd : 0 < d) (A R R' : M)
    (hR : R ∈ representatives n d) (hR' : R' ∈ representatives n d)
    (g g' : SL(2, ℤ)) (hg : g ∈ H0 d) (hg' : g' ∈ H0 d)
    (e : (g : M) * A = R) (e' : (g' : M) * A = R') : R = R' := by
  obtain ⟨r, s, t, rfl, hr, hrt, -, hds, hs0, hslt⟩ := hR
  obtain ⟨r', s', t', rfl, hr', hrt', -, hds', hs0', hslt'⟩ := hR'
  have hgi : ((g⁻¹ : SL(2, ℤ)) : M) * (g : M) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]
    simp
  obtain ⟨k, hk⟩ : ∃ k : SL(2, ℤ), k = g' * g⁻¹ := ⟨_, rfl⟩
  have hkR : (k : M) * !![r, s; 0, t] = !![r', s'; 0, t'] := by
    rw [← e, ← e', hk, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((g⁻¹ : SL(2, ℤ)) : M) (g : M) A, hgi, Matrix.one_mul]
  have hkmem : k ∈ H0 d := by
    rw [hk]
    exact (H0 d).mul_mem hg' ((H0 d).inv_mem hg)
  have hkd : d ∣ (k : M) 0 1 := hkmem
  obtain ⟨m, hm⟩ := hkd
  have hdetk : (k : M) 0 0 * (k : M) 1 1 - (k : M) 0 1 * (k : M) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe k
    rw [Matrix.det_fin_two] at h
    exact h
  have e00 : (k : M) 0 0 * r = r' := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hkR 0) 0
  have e01 : (k : M) 0 0 * s + (k : M) 0 1 * t = s' := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hkR 0) 1
  have e10 : (k : M) 1 0 * r = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hkR 1) 0
  have e11 : (k : M) 1 0 * s + (k : M) 1 1 * t = t' := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hkR 1) 1
  have hk10 : (k : M) 1 0 = 0 := by
    rcases mul_eq_zero.mp e10 with h | h
    · exact h
    · exact absurd h hr.ne'
  have hk00pos : 0 < (k : M) 0 0 := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hprod : (k : M) 0 0 * (k : M) 1 1 = 1 := by
    rw [hk10] at hdetk
    linarith
  have hk11pos : 0 < (k : M) 1 1 := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hk00 : (k : M) 0 0 = 1 := by
    have h1 : 1 ≤ (k : M) 0 0 := hk00pos
    have h2 : 1 ≤ (k : M) 1 1 := hk11pos
    nlinarith
  have hk11 : (k : M) 1 1 = 1 := by
    rw [hk00] at hprod
    linarith
  have hrr : r' = r := by
    rw [hk00] at e00
    linarith
  have htt : t' = t := by
    rw [hk10, hk11] at e11
    linarith
  have hss : s' = s + d * m * t := by
    rw [hk00, hm] at e01
    linarith
  have htpos : 0 < t := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hdt : 0 < d * t := mul_pos hd htpos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (0 : ℤ) ≤ -1 - m := by omega
      nlinarith [mul_nonneg hdt.le h1]
    · have h1 : (0 : ℤ) ≤ m - 1 := by omega
      nlinarith [mul_nonneg hdt.le h1]
  rw [hm0] at hss
  have hss' : s' = s := by
    rw [hss]
    ring
  subst hrr
  subst htt
  subst hss'
  rfl

end Mo300271c2

theorem OMA.solution : type_of% @OMA.S_mo_300271_c2.main := by
  intro n d hn hd
  refine ⟨Mo300271c2.H0 d, Mo300271c2.Xset n d, fun g => Iff.rfl, fun A => Iff.rfl,
    Mo300271c2.reps_sub n d, ?_, ?_⟩
  · intro A hA g hg
    exact Mo300271c2.stable n d A hA g hg
  · intro A hA
    obtain ⟨g, hg, hgR⟩ := Mo300271c2.exists_rep n d hn hd A hA
    refine ⟨(g : M) * A, ⟨hgR, g, hg, rfl⟩, ?_⟩
    rintro R ⟨hR, g', hg', rfl⟩
    exact Mo300271c2.unique_rep n d hn hd A _ _ hR hgR g' g hg' hg rfl rfl
