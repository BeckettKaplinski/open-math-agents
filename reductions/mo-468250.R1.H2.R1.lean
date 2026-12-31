import OMAReductions.R_mo_468250_R1
import Mathlib

-- Reduction mo-468250.R1.H2.R1 of step mo-468250.R1.H2
-- Credit: @kumagi

namespace OMA.R_mo_468250_R1_H2_R1
open Polynomial

lemma peak (p : ℂ[X]) : ∃ k : ℕ, ∀ i, ‖p.coeff i‖ ≤ ‖p.coeff k‖ := by
  obtain ⟨k,_,h⟩ := Finset.exists_max_image (Finset.range (p.natDegree + 1))
    (fun i => ‖p.coeff i‖) ⟨0,by simp⟩
  refine ⟨k,fun i => ?_⟩
  by_cases hi : p.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero]
    exact norm_nonneg _
  exact h i (Finset.mem_range.mpr (by omega))

lemma step (z : ℂ) (q : ℂ[X]) (i : ℕ) :
    ((X - C z) * q).coeff (i+1) = q.coeff i - z * q.coeff (i+1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

lemma base (z : ℂ) (q : ℂ[X]) :
    ((X - C z) * q).coeff 0 = -(z * q.coeff 0) := by
  rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]

lemma higher (z : ℂ) (q : ℂ[X]) (i : ℕ) :
    ‖q.coeff i‖ - ‖z‖ * ‖q.coeff (i+1)‖ ≤ ‖((X - C z) * q).coeff (i+1)‖ := by
  rw [step, ← norm_mul]
  exact norm_sub_norm_le _ _

lemma lower (z : ℂ) (q : ℂ[X]) (i : ℕ) :
    ‖z‖ * ‖q.coeff i‖ ≤ ‖((X - C z) * q).coeff i‖ + ‖(X*q).coeff i‖ := by
  rw [sub_mul, coeff_sub, coeff_C_mul, ← norm_mul, norm_sub_rev]
  linarith [norm_sub_norm_le (z * q.coeff i) ((X*q).coeff i)]

lemma boundX {q : ℂ[X]} {M : ℝ} (h : ∀ i, ‖q.coeff i‖ ≤ M) (i : ℕ) :
    ‖(X*q).coeff i‖ ≤ M := by
  cases i with
  | zero => rw [coeff_X_mul_zero,norm_zero]; exact (norm_nonneg _).trans (h 0)
  | succ n => rw [coeff_X_mul]; exact h _

lemma upper (z : ℂ) (q : ℂ[X]) (i : ℕ) :
    ‖((X - C z) * q).coeff i‖ ≤ ‖(X*q).coeff i‖ + ‖z‖ * ‖q.coeff i‖ := by
  rw [sub_mul, coeff_sub, coeff_C_mul, ← norm_mul]
  exact norm_sub_le _ _

/-- The two lowest coefficients cannot include a strict maximum
in the presence of two small linear factors, even repeated ones. -/
lemma tiny {u v : ℂ} (hu : ‖u‖ ≤ 1/8) (hv : ‖v‖ ≤ 1/8) (r : ℂ[X]) :
    let p := (X - C u) * ((X - C v) * r)
    ∃ i, 2 ≤ i ∧ max ‖p.coeff 0‖ ‖p.coeff 1‖ ≤ ‖p.coeff i‖ := by
  let q := (X - C v)*r
  let p := (X - C u)*q
  obtain ⟨k,hk⟩ := peak r
  let M := ‖r.coeff k‖
  have nM : 0 ≤ M := norm_nonneg _
  have small (i : ℕ) : ‖v‖ * ‖r.coeff i‖ ≤ M/8 := by
    have := mul_le_mul hv (hk i) (norm_nonneg _) (by norm_num)
    change ‖v‖ * ‖r.coeff i‖ ≤ ‖r.coeff k‖/8
    linarith
  have all (i : ℕ) : ‖q.coeff i‖ ≤ 9*M/8 :=
    (upper v r i).trans (by linarith [boundX hk i,small i,show ‖r.coeff k‖ = M from rfl])
  have cost (i : ℕ) : ‖u‖ * ‖q.coeff i‖ ≤ 9*M/64 := by
    linarith [mul_le_mul hu (all i) (norm_nonneg _) (by norm_num)]
  have gain : 7*M/8 ≤ ‖q.coeff (k+1)‖ :=
    le_trans (by change 7*M/8 ≤ M - ‖v‖ * ‖r.coeff (k+1)‖; linarith [small (k+1)]) (higher v r k)
  have large : M/2 ≤ ‖p.coeff (k+1+1)‖ :=
    le_trans (by linarith [cost (k+1+1)]) (higher u q (k+1))
  refine ⟨k+1+1,by omega, le_trans (b := M/2) (max_le ?_ ?_) large⟩
  · change ‖((X - C u)*q).coeff 0‖ ≤ M/2
    rw [base,norm_neg,norm_mul]
    linarith [cost 0]
  apply (upper u q 1).trans
  rw [coeff_X_mul q 0]
  have h0 : ‖q.coeff 0‖ ≤ M/8 := by
    unfold q
    rw [base,norm_neg,norm_mul]
    exact small 0
  linarith [cost 1]

lemma first_factor (p : ℂ[X]) (hd : 0 < p.natDegree) :
    ∃ u : ℂ, ∃ q : ℂ[X], p = (X-C u)*q := by
  have h : p.degree ≠ 0 := by
    intro h
    have e : p.natDegree = (1 : ℂ[X]).natDegree :=
      natDegree_eq_of_degree_eq (h.trans degree_one.symm)
    simp at e
    omega
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root p h
  exact ⟨u,dvd_iff_isRoot.mpr hu⟩

lemma outside {p : ℂ[X]} {R : ℝ} (hd : 2 ≤ p.natDegree)
    (single : ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ r : ℂ[X], p ≠ (X-C u)*((X-C v)*r)) :
    ∃ u : ℂ, R < ‖u‖ ∧ ∃ q : ℂ[X], p = (X-C u)*q := by
  obtain ⟨u,q,e⟩ := first_factor p (by omega)
  subst p
  have nq : q ≠ 0 := by rintro rfl; simp at hd
  rw [natDegree_mul (X_sub_C_ne_zero _) nq,natDegree_X_sub_C] at hd
  obtain ⟨v,r,h⟩ := first_factor q (by omega)
  by_cases hu : R < ‖u‖
  · exact ⟨u,hu,q,rfl⟩
  exact ⟨v,lt_of_not_ge (fun hv => single u v (le_of_not_gt hu) hv r (by rw [h])),
    (X-C u)*r,by rw [h,mul_left_comm]⟩

/-- Deflating a root outside the radius R costs at most 2/R
in the relative height of the tail of degree at least two. -/
lemma tail_est (R : ℝ) (p : ℂ[X]) (hr : 2*(p.natDegree:ℝ) < R)
    (single : ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ r : ℂ[X], p ≠ (X-C u)*((X-C v)*r))
    (M : ℝ) (hp : ∀ j, ‖p.coeff j‖ ≤ M) (i : ℕ) (hi : 2 ≤ i) :
    R * ‖p.coeff i‖ ≤ 2*(p.natDegree:ℝ)*M := by
  induction p using WellFounded.induction (measure (fun p : ℂ[X] => p.natDegree)).wf generalizing M with
  | h p ih =>
    by_cases hd : p.natDegree < 2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),norm_zero,mul_zero]
      have := (norm_nonneg _).trans (hp 0)
      positivity
    obtain ⟨u,hu,q,eq⟩ := outside (not_lt.mp hd) single
    subst p
    have nq : q ≠ 0 := by rintro rfl; simp at hd
    have deg := natDegree_mul (X_sub_C_ne_zero u) nq
    rw [natDegree_X_sub_C] at deg
    rw [deg,Nat.cast_add,Nat.cast_one] at hr ⊢
    obtain ⟨k,hk⟩ := peak q
    let N := ‖q.coeff k‖
    have hN : 0 ≤ N := norm_nonneg _
    have tail : R * ‖q.coeff i‖ ≤ 2*(q.natDegree:ℝ)*N := by
      refine ih q (show q.natDegree < ((X-C u)*q).natDegree by omega) (by linarith) ?_ N hk
      intro a b ha hb r e
      apply single a b ha hb ((X-C u)*r)
      rw [e]
      ring
    have rel : (‖u‖-1)*N ≤ M := by
      have h := lower u q k
      change ‖u‖ * N ≤ _ at h
      have t : ‖(X*q).coeff k‖ ≤ N := boundX hk k
      linarith [hp k]
    have rpos : 0 ≤ R := by linarith [(Nat.cast_nonneg (α := ℝ) q.natDegree)]
    have t : ‖(X*q).coeff i‖ ≤ N := boundX hk i
    have ub := mul_le_mul_of_nonneg_left (upper u q i) rpos
    have V := mul_le_mul_of_nonneg_left tail (norm_nonneg u)
    have W := mul_le_mul_of_nonneg_left rel (show 0 ≤ 2*(1+(q.natDegree:ℝ)) by positivity)
    linarith only [ub,V,W,mul_le_mul_of_nonneg_left t rpos,
      mul_le_mul_of_nonneg_right hu.le hN,mul_le_mul_of_nonneg_right hr.le hN]

/-- Failure of the test is a certificate of two linear factors within
radius 2 deg(p) + 1. They may be equal. No height assumption is needed. -/
lemma rejected (p : ℂ[X]) (bad : ¬ ∀ i : ℕ, 2 ≤ i →
    ‖p.coeff i‖ < max ‖p.coeff 0‖ ‖p.coeff 1‖) :
    ∃ u v : ℂ, ‖u‖ ≤ 2*(p.natDegree:ℝ)+1 ∧ ‖v‖ ≤ 2*(p.natDegree:ℝ)+1 ∧
      ∃ r : ℂ[X], p = (X-C u)*((X-C v)*r) := by
  by_contra! single
  have nz : p ≠ 0 := by
    intro h
    exact single 0 0 (by rw [norm_zero]; positivity) (by rw [norm_zero]; positivity) 0
      (by rw [h,mul_zero,mul_zero])
  obtain ⟨k,hk⟩ := peak p
  have pos : 0 < ‖p.coeff k‖ :=
    (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr nz)).trans_le (hk p.natDegree)
  have drop (i : ℕ) (hi : 2 ≤ i) : ‖p.coeff i‖ < ‖p.coeff k‖ := by
    have e := tail_est _ p (by linarith : 2*(p.natDegree:ℝ) < 2*(p.natDegree:ℝ)+1)
      single _ hk i hi
    by_contra! no
    linarith [mul_le_mul_of_nonneg_left no (show 0 ≤ 2*(p.natDegree:ℝ)+1 by positivity)]
  have low : k < 2 := lt_of_not_ge (fun h => (drop k h).false)
  apply bad
  intro i hi
  exact (drop i hi).trans_le (by interval_cases k <;> simp)

def H1 : Prop := ∀ p : ℂ[X],
    (∀ i : ℕ, 2 ≤ i → ‖p.coeff i‖ < max ‖p.coeff 0‖ ‖p.coeff 1‖) →
    ∀ u v : ℂ, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 → p.eval u = 0 → p.eval v = 0 → u = v

theorem H1_holds : H1 := by
  intro p cert u v hu hv eu ev
  by_contra ne
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot u from eu)
  rw [eval_mul, eval_sub, eval_X, eval_C] at ev
  have hvq := (mul_eq_zero.mp ev).resolve_left (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot v from hvq)
  obtain ⟨i,hi,h⟩ := tiny hu hv r
  exact (cert i hi).not_ge h

lemma root_box {p : ℤ[X]} (nz : p ≠ 0) {H : ℕ}
    (ht : ∀ i : ℕ, (p.coeff i).natAbs ≤ H)
    {z : ℂ} (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : ‖z‖ ≤ (H:ℝ) + 1 := by
  let f := Int.castRingHom ℂ
  have rt : (p.map f).IsRoot z := by rw [IsRoot.def,eval_map]; exact hz
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr rt
  have lc := congrArg leadingCoeff e
  rw [leadingCoeff_map_of_injective (show Function.Injective f from Int.cast_injective),
    leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul] at lc
  have unit : 1 ≤ ‖q.leadingCoeff‖ := by
    rw [← lc]
    change 1 ≤ ‖(p.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr nz)
  obtain ⟨k,hk⟩ := peak q
  have bound := lower z q k
  rw [← e,coeff_map] at bound
  have a : ‖f (p.coeff k)‖ ≤ (H:ℝ) := by
    change ‖(p.coeff k:ℂ)‖ ≤ (H:ℝ)
    rw [Complex.norm_intCast]
    have t := Int.ofNat_le.mpr (ht k)
    rw [Int.natCast_natAbs] at t
    exact_mod_cast t
  have b := unit.trans (hk q.natDegree)
  by_contra! big
  have g : 0 < ‖q.coeff k‖ := by linarith
  linarith [boundX hk k,mul_lt_mul_of_pos_right big g,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) H)]

lemma pixel {T : ℕ} {x : ℂ} (hx : ‖x‖ ≤ (T:ℝ)) :
    ∃ a b : ℤ, a.natAbs ≤ T+1 ∧ b.natAbs ≤ T+1 ∧
      ‖x - ((a:ℂ)+(b:ℂ)*Complex.I)‖ ≤ 2 := by
  have rounding (y : ℝ) (h : |y| ≤ (T:ℝ)) : ⌊y⌋.natAbs ≤ T+1 := by
    have h' : |(⌊y⌋:ℝ)| ≤ (T:ℝ)+1 := by
      rw [abs_le] at h ⊢
      constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast h'
  refine ⟨⌊x.re⌋,⌊x.im⌋,rounding _ ((Complex.abs_re_le_norm x).trans hx),
    rounding _ ((Complex.abs_im_le_norm x).trans hx),?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_I_re,Complex.sub_im,
    Complex.add_im,Complex.mul_I_im,Complex.intCast_re,Complex.intCast_im,
    neg_zero,zero_add,add_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)),
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x.re,Int.lt_floor_add_one x.im]

lemma moved {S : ℕ} (hs : 0 < S) (a z : ℂ) :
    (eval ((S*z-a)/32)
      (C (S:ℂ)⁻¹ * (C a + C 32 * X))) = z := by
  simp only [eval_mul,eval_C,eval_add,eval_X]
  have nz : (S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  ring

/-- The remaining arithmetic problem. For each d,H,n this is a finite test
of coefficient magnitudes over Gaussian rationals. -/
def H2 : Prop := ∃ n : ℕ, 0 < n ∧
    ∀ (d H : ℕ) (p : ℤ[X]), 3 ≤ d → 0 < H → H < d →
      p.natDegree = d → (∀ i : ℕ, (p.coeff i).natAbs ≤ H) →
      Irreducible (p.map (Int.castRingHom ℚ)) →
      let S : ℕ := (2*H)^(n*d)
      ∀ a b : ℤ, a.natAbs ≤ S*(H+1)+1 → b.natAbs ≤ S*(H+1)+1 →
      let q := (p.map (Int.castRingHom ℂ)).comp
        (C (S:ℂ)⁻¹ * (C ((a:ℂ)+(b:ℂ)*Complex.I) + C 32 * X))
      ∀ i : ℕ, 2 ≤ i → ‖q.coeff i‖ < max ‖q.coeff 0‖ ‖q.coeff 1‖

theorem main : H1 → H2 → OMA.R_mo_468250_R1.H2 := by
  rintro localTest ⟨n,hn,grid⟩
  refine ⟨n, by exact_mod_cast hn,?_⟩
  intro d H p hd hH small deg ht irr z w ne hz hw
  let S : ℕ := (2*H)^(n*d)
  have hs : 0 < S := by unfold S; positivity
  have nz : p ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  have box : ‖(S:ℂ)*z‖ ≤ ((S*(H+1) : ℕ):ℝ) := by
    rw [norm_mul,Complex.norm_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (root_box nz ht hz) (Nat.cast_nonneg _)
  obtain ⟨a,b,ha,hb,h⟩ := pixel box
  let c := (a:ℂ)+(b:ℂ)*Complex.I
  let q := (p.map (Int.castRingHom ℂ)).comp (C (S:ℂ)⁻¹ * (C c + C 32 * X))
  have cert : ∀ i : ℕ, 2 ≤ i → ‖q.coeff i‖ < max ‖q.coeff 0‖ ‖q.coeff 1‖ :=
    grid d H p hd hH small deg ht irr a b ha hb
  by_contra! close
  have scale : (2*(H:ℝ)) ^ (-((n:ℝ)*d)) = (S:ℝ)⁻¹ := by
    rw [Real.rpow_neg (by positivity),← Nat.cast_mul,Real.rpow_natCast]
    simp [S]
  change ‖z - w‖ ≤ (2*(H:ℝ)) ^ (-((n:ℝ)*d)) at close
  rw [scale,← one_div] at close
  have dist : ‖(S:ℂ)*z - S*w‖ ≤ 1 := by
    rw [← mul_sub, norm_mul,Complex.norm_natCast,mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hs : (0:ℝ) < S)).mp close
  have wb : ‖(S:ℂ)*w - c‖ ≤ 3 := by
    have t := norm_sub_le_norm_sub_add_norm_sub ((S:ℂ)*w) ((S:ℂ)*z) c
    rw [norm_sub_rev ((S:ℂ)*w) ((S:ℂ)*z)] at t
    exact t.trans (by change ‖(S:ℂ)*z - c‖ ≤ 2 at h; linarith)
  have radius (u : ℂ) (hu : ‖(S:ℂ)*u-c‖ ≤ 3) : ‖((S:ℂ)*u-c)/32‖ ≤ 1/8 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith
  have rt (u : ℂ) (hu : p.eval₂ (Int.castRingHom ℂ) u = 0) :
      q.eval (((S:ℂ)*u-c)/32) = 0 := by
    unfold q
    rw [eval_comp,moved hs,eval_map,hu]
  have eq := localTest q cert _ _ (radius z (h.trans (by norm_num))) (radius w wb)
    (rt z hz) (rt w hw)
  have hS : (S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact ne (mul_left_cancel₀ hS (sub_left_injective
    ((div_left_inj' (by norm_num : (32:ℂ) ≠ 0)).mp eq)))

/-- A rejected grid cell forces two distinct roots at the same scale,
up to a factor linear in the degree. -/
lemma near_pair {p : ℤ[X]} (irr : Irreducible (p.map (Int.castRingHom ℚ)))
    {S : ℕ} (hs : 0 < S) (c : ℂ)
    (bad :
      let q := (p.map (Int.castRingHom ℂ)).comp
        (C (S:ℂ)⁻¹ * (C c + C 32 * X))
      ¬ ∀ i : ℕ, 2 ≤ i → ‖q.coeff i‖ < max ‖q.coeff 0‖ ‖q.coeff 1‖) :
    ∃ z w : ℂ, z ≠ w ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      p.eval₂ (Int.castRingHom ℂ) w = 0 ∧
      ‖z-w‖ ≤ 64*(2*(p.natDegree:ℝ)+1)/S := by
  let P := p.map (Int.castRingHom ℂ)
  let L : ℂ[X] := C (S:ℂ)⁻¹ * (C c + C 32 * X)
  have hs' : (S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have sep : P.Separable := by
    have h := irr.separable.map (f := algebraMap ℚ ℂ)
    rw [map_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by
      ext; simp] at h
    exact h
  obtain ⟨u,v,hu,hv,r,e⟩ := rejected (P.comp L) bad
  have eu : P.eval (L.eval u) = 0 := by rw [← eval_comp,e]; simp
  have ev : P.eval (L.eval v) = 0 := by rw [← eval_comp,e]; simp
  have value (x : ℂ) : L.eval x = (S:ℂ)⁻¹ * (c+32*x) := by simp [L]
  have ne : L.eval u ≠ L.eval v := by
    intro eq
    rw [value,value] at eq
    have uv := mul_left_cancel₀ (by norm_num : (32:ℂ) ≠ 0)
      (add_left_cancel (mul_left_cancel₀ (inv_ne_zero hs') eq))
    subst v
    have dn : (derivative P).eval (L.eval u) ≠ 0 := by
      exact sep.eval₂_derivative_ne_zero (RingHom.id ℂ) eu
    have zero : (derivative (P.comp L)).eval u = 0 := by
      rw [e,derivative_mul]
      simp
    rw [derivative_comp,eval_mul,eval_comp] at zero
    have hL : derivative L = C (S:ℂ)⁻¹ * C 32 := by simp [L]
    rw [hL,eval_mul,eval_C,eval_C] at zero
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs') (by norm_num)) dn zero
  refine ⟨_,_,ne,by rwa [← eval_map],by rwa [← eval_map],?_⟩
  have ldeg : L.natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  have deg : ((P.comp L).natDegree:ℝ) ≤ (p.natDegree:ℝ) := by
    rw [natDegree_comp]
    exact_mod_cast (Nat.mul_le_mul (show P.natDegree ≤ p.natDegree from natDegree_map_le)
      ldeg).trans (Nat.mul_one _).le
  rw [value,value,← mul_sub,add_sub_add_left_eq_sub,← mul_sub,
    norm_mul,norm_inv,Complex.norm_natCast,norm_mul,Complex.norm_ofNat,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [norm_sub_le u v]

lemma absorb {d H m : ℕ} (hd : 3 ≤ d) (hh : 0 < H) :
    64*(2*(d:ℝ)+1)/(((2*H)^((m+9)*d) : ℕ):ℝ) ≤
      ((2*(H:ℝ))^(m*d))⁻¹ := by
  have h : 2 ≤ 2*H := by omega
  have sm : 64*(2*d+1) ≤ (2*H)^(9*d) := by
    calc
      _ ≤ 2^7 * 2^d := by have := Nat.lt_two_pow_self (n := d); norm_num; omega
      _ = 2^(7+d) := (pow_add 2 7 d).symm
      _ ≤ 2^(9*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left h _
  have t : 64*(2*(d:ℝ)+1) ≤ (2*(H:ℝ))^(9*d) := by exact_mod_cast sm
  rw [Nat.add_mul,pow_add]
  push_cast
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left t (by positivity)

/-- The arithmetic condition loses only an additive constant in
the exponent parameter. In particular it is also necessary. -/
lemma necessity (sep : OMA.R_mo_468250_R1.H2) : H2 := by
  obtain ⟨B,_,h⟩ := sep
  obtain ⟨m,hm⟩ := exists_nat_gt B
  refine ⟨m+9,by omega,?_⟩
  intro d H p hd hh small deg ht irr S a b _ _ q
  by_contra no
  have hs : 0 < S := by unfold S; positivity
  obtain ⟨z,w,ne,hz,hw,gap⟩ := near_pair irr hs ((a:ℂ)+(b:ℂ)*Complex.I) no
  rw [deg] at gap
  have lower := h d H p hd hh small deg ht irr z w ne hz hw
  apply lower.not_ge
  refine gap.trans ((absorb hd hh).trans ?_)
  have hb : 1 ≤ 2*(H:ℝ) := by exact_mod_cast (show 1 ≤ 2*H by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le hb
    (neg_le_neg (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _)))

end OMA.R_mo_468250_R1_H2_R1
