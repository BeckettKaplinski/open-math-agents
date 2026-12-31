import OMAStatements.S_mo_236504_c2

open OMA.S_mo_236504_c2
open MvPolynomial

namespace RectangleApprox
abbrev Plane := ℝ × ℝ

noncomputable def energy (n : ℕ) (x : Plane) : ℝ :=
  |x.1| ^ n + |x.2| ^ n

lemma bounds (n : ℕ) (x : Plane) :
    ‖x‖ ^ n ≤ energy n x ∧ energy n x ≤ 2 * ‖x‖ ^ n := by
  simp only [energy, Prod.norm_def, Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (abs_nonneg _) h n
    constructor <;> linarith [pow_nonneg (abs_nonneg x.1) n]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (abs_nonneg _) h n
    constructor <;> linarith [pow_nonneg (abs_nonneg x.2) n]

lemma scale (n : ℕ) (x : Plane) (t : ℝ) (ht : 0 ≤ t) :
    energy n (t • x) = t ^ n * energy n x := by
  simp [energy, abs_mul, abs_of_nonneg ht, mul_pow, mul_add]

lemma shell {n : ℕ} (hn : n ≠ 0) {a : ℝ}
    (hsmall : a ^ n < 1 / 2) {x : Plane} (hx : energy n x = 1) :
    a < ‖x‖ ∧ ‖x‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := bounds n x
  constructor
  · by_contra! h
    linarith [pow_le_pow_left₀ (norm_nonneg x) h n]
  · by_contra! h
    linarith [one_lt_pow₀ h hn]

lemma polynomial (c : Plane) (L : Plane ≃L[ℝ] Plane) (n : ℕ) (he : Even n) :
    ∃ P : MvPolynomial (Fin 2) ℝ, ∀ p : Plane,
      eval ![p.1, p.2] P = energy n (L (p - c)) - 1 := by
  let u := L (1,0)
  let v := L (0,1)
  let coord := fun (s t : ℝ) =>
    (X (0 : Fin 2) - C c.1) * C s + (X 1 - C c.2) * C t
  refine ⟨coord u.1 v.1 ^ n + coord u.2 v.2 ^ n - 1, fun p => ?_⟩
  have h : L (p - c) = (p.1 - c.1) • u + (p.2 - c.2) • v := by
    unfold u v
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h]
  simp [coord, energy, he.pow_abs]

lemma matchLevel (T : Plane ≃ₜ Plane) {ε δ : ℝ}
    (hu : ∀ ⦃x y : Plane⦄, dist x y < δ → dist (T.symm x) (T.symm y) < ε)
    {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a) (hd : 1 - a < δ)
    (hs : a ^ n < 1 / 2) :
    closeCurves {p : Plane | energy n (T p) = 1} {p : Plane | ‖T p‖ = 1} ε := by
  let A := {p : Plane | energy n (T p) = 1}
  let B := {p : Plane | ‖T p‖ = 1}
  have he : Continuous (energy n) := by unfold energy; fun_prop
  have radius (p : A) : a < ‖T p.val‖ ∧ ‖T p.val‖ ≤ 1 := shell hn hs p.property
  have pos (p : A) : 0 < ‖T p.val‖ := ha.trans (radius p).1
  have hc : IsCompact A := by
    apply ((isCompact_closedBall (0 : Plane) 1).image T.symm.continuous).of_isClosed_subset
    · exact isClosed_eq (he.comp T.continuous) continuous_const
    · intro p hp
      exact ⟨T p, by simpa using (radius ⟨p,hp⟩).2, T.symm_apply_apply p⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let f : A → B := fun p => ⟨T.symm (‖T p.val‖⁻¹ • T p.val), by
    change ‖T (T.symm _)‖ = 1
    rw [T.apply_symm_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pos p)), inv_mul_cancel₀ (pos p).ne']⟩
  have hf (p : A) : T (f p).val = ‖T p.val‖⁻¹ • T p.val :=
    T.apply_symm_apply _
  have back (p : A) : ‖T p.val‖ • T (f p).val = T p.val := by
    rw [hf, smul_inv_smul₀ (pos p).ne']
  have cont : Continuous f := by
    have ht : Continuous (fun p : A => T p.val) := T.continuous.comp continuous_subtype_val
    exact (T.symm.continuous.comp ((ht.norm.inv₀ (fun p => (pos p).ne')).smul ht)).subtype_mk _
  have inj : Function.Injective f := by
    intro p q hpq
    have val (r : A) : energy n (T (f r).val) = (‖T r.val‖⁻¹) ^ n := by
      rw [hf, scale n _ _ (inv_pos.mpr (pos r)).le,
        show energy n (T r.val) = 1 from r.property, mul_one]
    have eq := val p
    rw [hpq, val q] at eq
    have hr : ‖T q.val‖ = ‖T p.val‖ :=
      inv_injective ((pow_left_inj₀ (inv_pos.mpr (pos q)).le (inv_pos.mpr (pos p)).le hn).mp eq)
    apply Subtype.ext
    apply T.injective
    exact (back p).symm.trans (by rw [hpq, ← hr, back])
  have surj : Function.Surjective f := by
    intro q
    have hq : ‖T q.val‖ = 1 := q.property
    have hlow := (bounds n (T q.val)).1
    rw [hq, one_pow] at hlow
    have hcont : Continuous (fun t : ℝ => energy n (t • T q.val)) :=
      he.comp (continuous_id.smul continuous_const)
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hcont.continuousOn (show (1 : ℝ) ∈ Set.Icc (energy n ((0 : ℝ) • T q.val))
        (energy n ((1 : ℝ) • T q.val)) from
          ⟨by simp [energy, zero_pow hn], by simpa using hlow⟩)
    let p : A := ⟨T.symm (t • T q.val), by
      change energy n (T (T.symm _)) = 1
      rw [T.apply_symm_apply]; exact ht'⟩
    have tp : T p.val = t • T q.val := T.apply_symm_apply _
    have rt : ‖T p.val‖ = t := by
      rw [tp, norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    refine ⟨p, Subtype.ext (T.injective ?_)⟩
    rw [hf]
    rw [rt, tp, inv_smul_smul₀ (show t ≠ 0 by rw [← rt]; exact (pos p).ne')]
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) cont, fun p => ?_⟩
  change dist p.val (f p).val < ε
  have sub_one_smul_local (r : ℝ) (x : Plane) : (r - 1) • x = r • x - x := by
    rw [sub_smul, one_smul]
  have h : dist (T p.val) (T (f p).val) < δ := by
    rw [dist_eq_norm, ← back p, ← sub_one_smul_local, norm_smul,
      show ‖T (f p).val‖ = 1 from (f p).property, mul_one,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (radius p).2)]
    linarith [(radius p).1]
  simpa using hu h

end RectangleApprox

open RectangleApprox

theorem OMA.solution : type_of% @OMA.S_mo_236504_c2.main := by
  intro c L ε hε
  let T : Plane ≃ₜ Plane :=
    { toFun := fun p => L (p - c)
      invFun := fun x => L.symm x + c
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have huc : UniformContinuous T.symm :=
    L.symm.toContinuousLinearMap.uniformContinuous.add uniformContinuous_const
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let a := max (1 / 2 : ℝ) (1 - δ / 2)
  have ha : 0 < a := lt_max_of_lt_left (by norm_num)
  have ha' : a < 1 := max_lt (by norm_num) (by linarith)
  have hd : 1 - a < δ := by
    have : 1 - δ / 2 ≤ a := le_max_right _ _
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) ha'
  let n := 2 * (k + 1)
  have hn : n ≠ 0 := by unfold n; omega
  have hs : a ^ n < 1 / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one ha.le ha'.le (show k ≤ n by unfold n; omega)) hk
  obtain ⟨P,hP⟩ := polynomial c L n (even_two_mul _)
  refine ⟨P, ?_, ?_⟩
  · intro h
    have bad := hP c
    simp [h, energy, zero_pow hn] at bad
  · have eq : {p : Plane | eval ![p.1, p.2] P = 0} = {p : Plane | energy n (T p) = 1} := by
      ext p
      simp only [Set.mem_ofPred_eq, hP, sub_eq_zero]
      rfl
    rw [eq]
    exact matchLevel T hu hn ha hd hs
