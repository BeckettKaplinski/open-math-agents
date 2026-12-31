import OMAStatements.S_mo_300271_c2
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_300271_c2
open scoped MatrixGroups

theorem cmul (a b : SL(2, ℤ)) (A : M) : ((a * b : SL(2, ℤ)) : M) * A = (a : M) * ((b : M) * A) := by
  have h : ((a * b : SL(2, ℤ)) : M) = (a : M) * (b : M) := Matrix.SpecialLinearGroup.coe_mul a b
  rw [h, Matrix.mul_assoc]

theorem cone (A : M) : ((1 : SL(2, ℤ)) : M) * A = A := by
  have h : ((1 : SL(2, ℤ)) : M) = 1 := Matrix.SpecialLinearGroup.coe_one
  rw [h, Matrix.one_mul]

/-- The congruence subgroup of matrices whose upper right entry is divisible by d. -/
def H (d : ℤ) : Subgroup SL(2, ℤ) where
  carrier := {g | d ∣ (g : M) 0 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have ha' : d ∣ (a : M) 0 1 := ha
    have hb' : d ∣ (b : M) 0 1 := hb
    have h : ((a * b : SL(2, ℤ)) : M) = (a : M) * (b : M) := Matrix.SpecialLinearGroup.coe_mul a b
    change d ∣ ((a * b : SL(2, ℤ)) : M) 0 1
    rw [h, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_left hb' _) (Dvd.dvd.mul_right ha' _)
  inv_mem' := by
    intro a ha
    have ha' : d ∣ (a : M) 0 1 := ha
    have h : ((a⁻¹ : SL(2, ℤ)) : M) = Matrix.adjugate (a : M) := Matrix.SpecialLinearGroup.coe_inv a
    change d ∣ ((a⁻¹ : SL(2, ℤ)) : M) 0 1
    rw [h, Matrix.adjugate_fin_two]
    simpa using ha'

theorem mem_H (d : ℤ) (g : SL(2, ℤ)) : g ∈ H d ↔ d ∣ (g : M) 0 1 := Iff.rfl

def X (n d : ℤ) : Set M := {A | primitive A ∧ A.det = n ∧ d ∣ A 0 1 ∧
          ∃ r α β : ℤ, 0 < r ∧ A 0 0 = r * α ∧ A 1 0 = r * β ∧
            IsCoprime α β ∧ IsCoprime α d}

theorem prim_mul (A : M) (hA : primitive A) (g : SL(2, ℤ)) : primitive ((g : M) * A) := by
  intro a ha
  apply hA a
  have h : A = ((g⁻¹ : SL(2, ℤ)) : M) * ((g : M) * A) := by
    rw [← cmul, inv_mul_cancel, cone]
  intro i j
  rw [h, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (ha k j) _

theorem det_g (g : SL(2, ℤ)) : (g : M) 0 0 * (g : M) 1 1 - (g : M) 0 1 * (g : M) 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem stable (n d : ℤ) (A : M) (hA : A ∈ X n d) (g : SL(2, ℤ)) (hg : g ∈ H d) :
    (g : M) * A ∈ X n d := by
  obtain ⟨hp, hdet, hs, r, α, β, hr, h0, h1, ⟨u, v, huv⟩, ⟨x, y, hxy⟩⟩ := hA
  have dg := det_g g
  obtain ⟨k, hk⟩ := (mem_H d g).1 hg
  refine ⟨prim_mul A hp g, by rw [Matrix.det_mul, g.det_coe, hdet, one_mul], ?_, r,
    (g : M) 0 0 * α + (g : M) 0 1 * β, (g : M) 1 0 * α + (g : M) 1 1 * β, hr, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_left hs _) (Dvd.dvd.mul_right ((mem_H d g).1 hg) _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; ring
  · refine ⟨u * (g : M) 1 1 - v * (g : M) 1 0, v * (g : M) 0 0 - u * (g : M) 0 1, ?_⟩
    linear_combination (u * α + v * β) * dg + huv
  · have h1 : IsCoprime ((g : M) 0 0) d :=
      ⟨(g : M) 1 1, - k * (g : M) 1 0, by rw [hk] at dg; linear_combination dg⟩
    have h2 : IsCoprime ((g : M) 0 0 * α) d := h1.mul_left ⟨x, y, hxy⟩
    rw [hk, mul_assoc]
    exact h2.add_mul_left_left _

theorem gcd_iff (r s t : ℤ) : Int.gcd ((Int.gcd r t : ℕ) : ℤ) s = 1 ↔ primitive !![r, s; 0, t] := by
  constructor
  · intro h a ha
    have h0 : a ∣ r := by simpa using ha 0 0
    have h1 : a ∣ s := by simpa using ha 0 1
    have h2 : a ∣ t := by simpa using ha 1 1
    have := Int.dvd_coe_gcd (Int.dvd_coe_gcd h0 h2) h1
    rw [h] at this
    exact isUnit_of_dvd_one (by simpa using this)
  · intro h
    have hu := h ((Int.gcd ((Int.gcd r t : ℕ) : ℤ) s : ℕ) : ℤ) (by
      have a1 := Int.gcd_dvd_left (a := ((Int.gcd r t : ℕ) : ℤ)) (b := s)
      have a2 := Int.gcd_dvd_right (a := ((Int.gcd r t : ℕ) : ℤ)) (b := s)
      have a3 := a1.trans (Int.gcd_dvd_left (a := r) (b := t))
      have a4 := a1.trans (Int.gcd_dvd_right (a := r) (b := t))
      intro i j
      fin_cases i <;> fin_cases j
      · simpa using a3
      · simpa using a2
      · simp
      · simpa using a4)
    simpa using Int.isUnit_iff_natAbs_eq.1 hu

theorem rep_sub (n d : ℤ) : representatives n d ⊆ X n d := by
  rintro A ⟨r, s, t, rfl, hr, hn, hg, hd, -, -⟩
  refine ⟨(gcd_iff r s t).1 hg, by rw [Matrix.det_fin_two]; simpa using hn, by simpa using hd,
    r, 1, 0, hr, by simp, by simp, isCoprime_one_left, isCoprime_one_left⟩

theorem exist (n d : ℤ) (hn : 0 < n) (hd : 0 < d) (A : M) (hA : A ∈ X n d) :
    ∃ g ∈ H d, (g : M) * A ∈ representatives n d := by
  obtain ⟨r, α, β, hr, h0, h1, hab, had⟩ := hA.2.2.2
  obtain ⟨u, v, huv⟩ := had.mul_right hab
  let g : SL(2, ℤ) := ⟨!![u, v * d; -β, α], by rw [Matrix.det_fin_two]; simp; linarith⟩
  have hgH : g ∈ H d := (mem_H d g).2 (by simp [g])
  have hB := stable n d A hA g hgH
  have b0 : ((g : M) * A) 0 0 = r := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; simp [g]; linear_combination r * huv
  have b1 : ((g : M) * A) 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; simp [g]; ring
  generalize hBdef : (g : M) * A = B at hB b0 b1
  have hdet := hB.2.1
  rw [Matrix.det_fin_two, b0, b1] at hdet
  have hrt : r * B 1 1 = n := by linarith
  have ht : 0 < B 1 1 := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨s, hs⟩ := hB.2.2.1
  let q : ℤ := - (s / B 1 1)
  let k : SL(2, ℤ) := ⟨!![1, d * q; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  have hkH : k ∈ H d := (mem_H d k).2 (by simp [k])
  have hC : (k : M) * B = !![r, d * (s % B 1 1); 0, B 1 1] := by
    have e := Int.emod_add_mul_ediv s (B 1 1)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp [k, b0, b1]
    · simp [k, hs, q]; linear_combination (-d) * e
    · simp [k, b1]
    · simp [k]
  refine ⟨k * g, (H d).mul_mem hkH hgH, ?_⟩
  rw [cmul, hBdef]
  have hp := (stable n d B hB k hkH).1
  rw [hC] at hp ⊢
  exact ⟨r, _, _, rfl, hr, hrt, (gcd_iff _ _ _).2 hp, dvd_mul_right _ _,
    mul_nonneg hd.le (Int.emod_nonneg _ ht.ne'),
    mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ ht) hd⟩

theorem uniq (n d : ℤ) (hn : 0 < n) (hd : 0 < d) (R S : M) (hR : R ∈ representatives n d)
    (hS : S ∈ representatives n d) (h : SL(2, ℤ)) (hh : h ∈ H d) (e : (h : M) * R = S) : S = R := by
  obtain ⟨r, s, t, rfl, hr, hrt, -, -, hs0, hs1⟩ := hR
  obtain ⟨r', s', t', rfl, hr', hrt', -, -, hs0', hs1'⟩ := hS
  have dg := det_g h
  obtain ⟨k, hk⟩ := (mem_H d h).1 hh
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  have c0 : (h : M) 1 0 = 0 := by
    rcases e10 with h | h
    · exact h
    · omega
  rw [c0] at dg e11
  have hapos : 0 < (h : M) 0 0 := by
    by_contra hc; push Not at hc; nlinarith
  have a1 : (h : M) 0 0 = 1 := by
    have : (h : M) 0 0 * (h : M) 1 1 = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 this with h | h <;> omega
  rw [a1] at dg e00 e01
  have e1 : (h : M) 1 1 = 1 := by linarith
  rw [e1] at e11
  have ht : 0 < t := by
    by_contra hc; push Not at hc; nlinarith
  have hdt : 0 < d * t := mul_pos hd ht
  rw [hk] at e01
  have r1 : r' = r := by linarith
  have t1 : t' = t := by linarith
  rw [t1] at hs1'
  have k0 : k = 0 := by
    have k1 : k < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have k2 : -1 < k := by
      by_contra hc; push Not at hc; nlinarith
    omega
  subst k0
  have s1 : s' = s := by linarith
  rw [r1, s1, t1]

end OMA_Helpers

open Matrix OMA.S_mo_300271_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_300271_c2.main := by
  intro n d hn hd
  refine ⟨OMA_Helpers.H d, OMA_Helpers.X n d, OMA_Helpers.mem_H d, fun A => Iff.rfl,
    OMA_Helpers.rep_sub n d, OMA_Helpers.stable n d, ?_⟩
  intro A hA
  obtain ⟨g, hg, hR⟩ := OMA_Helpers.exist n d hn hd A hA
  refine ⟨_, ⟨hR, g, hg, rfl⟩, ?_⟩
  rintro S ⟨hS, g', hg', rfl⟩
  refine OMA_Helpers.uniq n d hn hd _ _ hR hS (g' * g⁻¹)
    ((OMA_Helpers.H d).mul_mem hg' ((OMA_Helpers.H d).inv_mem hg)) ?_
  rw [← OMA_Helpers.cmul, inv_mul_cancel_right]
