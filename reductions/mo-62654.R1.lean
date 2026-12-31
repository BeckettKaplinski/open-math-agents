import OMAStatements.S_mo_62654

/-!
# Reflection-embedding characterization and generator-twist duality for `KO^n` / `KO^(-n)`

Source: https://mathoverflow.net/questions/62654

Splits `mo-62654` into two classical hypotheses:
* `H1`: for every `m : ℤ`, there exists a stable graded real Clifford representation `a : Action m H`.
* `H2`: for any stable `a : Action m H` and basepoint `base = 1 ∈ fred`, the skew-adjoint Cayley
  space `cayley a true` is homotopy equivalent to `KO base m` (Atiyah–Singer / Hohnhold–Stolz–Teichner).

Unconditionally proved here:
1. `base := ⟨1, isFredholm_one⟩ : fred` with `base.val = 1`.
2. For every `m : ℤ`, `a : Action m H`, and `skew : Bool`, the reflection map `P ↦ 1 - 2P` defines
   a continuous topological embedding `modules a → cayley a skew` whose range is precisely the
   self-adjoint locus `{U | star U.val = U.val}` (using finite-rank ⇒ compact and compact
   projection ⇒ finite-dimensional range via Riesz's theorem).
3. Generator-twist duality `flipAction : Action m V → Action (-m) V` (`gen i ↦ grade * gen i`),
   preserving `Stable` and identifying `cayley (flipAction a) true = cayley a false` as sets.
4. For `d ∈ {0, 4}`, `(-( -(n + d))) % 8 = (-(-n + d)) % 8`, identifying `KO base (-(n + d))`
   with `KO base (-n + d)` and reducing both `Represents a true base (n + d)` and
   `Represents a false base (-n + d)` to `H1` and `H2`.
-/

namespace OMA.R_mo_62654_R1

open OMA.S_mo_62654

/-! ### 1. Identity operator is Fredholm -/

private lemma isFredholm_one : (1 : Op).IsFredholm :=
  ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := (1 : Op))
    (LinearEquiv.refl ℝ H).isQuasiInverse

/-! ### 2. Compactness and finite-dimensional range for projections -/

private lemma isCompactOperator_of_finiteDimensional_range (P : Op)
    (hfin : FiniteDimensional ℝ P.range) : IsCompactOperator (P : H → H) := by
  change IsCompactOperator (P.toLinearMap : H → H)
  rw [isCompactOperator_iff_image_closedBall_subset_compact P.toLinearMap zero_lt_one]
  let Ksub : Set P.range := Metric.closedBall (0 : P.range) ‖P‖
  have hKsub : IsCompact Ksub := isCompact_closedBall (0 : P.range) ‖P‖
  refine ⟨Subtype.val '' Ksub, hKsub.image continuous_subtype_val, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  refine ⟨⟨P x, ⟨x, rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  change ‖P x‖ ≤ ‖P‖
  calc ‖P x‖ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
    _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg P)
    _ = ‖P‖ := mul_one ‖P‖

private lemma finiteDimensional_range_of_isCompactOperator_idemp (P : Op)
    (hcomp : IsCompactOperator (P : H → H)) (hidem : P * P = P) :
    FiniteDimensional ℝ P.range := by
  have hPfix : ∀ y : P.range, P y.1 = y.1 := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact congrArg (fun T : Op => T x) hidem
  have hclosed_range : IsClosed (P.range : Set H) := by
    have heq : (P.range : Set H) = (1 - P : Op) ⁻¹' {0} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        change (1 - P) (P x) = 0
        have h : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
        exact congrArg (fun T : Op => T x) h
      · intro hy
        change y - P y = 0 at hy
        exact ⟨y, (sub_eq_zero.mp hy).symm⟩
    rw [heq]
    exact isClosed_singleton.preimage (1 - P).continuous
  have hK : IsCompact (closure (P '' Metric.closedBall (0 : H) 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hsub : Subtype.val '' Metric.closedBall (0 : P.range) 1 ⊆
      closure (P '' Metric.closedBall (0 : H) 1) := by
    rintro y ⟨⟨z, hz⟩, hzball, rfl⟩
    apply subset_closure
    refine ⟨z, ?_, hPfix ⟨z, hz⟩⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hzball
  have hclosed_img : IsClosed (Subtype.val '' Metric.closedBall (0 : P.range) 1) := by
    have heq : Subtype.val '' Metric.closedBall (0 : P.range) 1 =
        (P.range : Set H) ∩ Metric.closedBall (0 : H) 1 := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzball, rfl⟩
        exact ⟨hz, by simpa [Metric.mem_closedBall, dist_zero_right] using hzball⟩
      · rintro ⟨hy, hyball⟩
        exact ⟨⟨y, hy⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hyball, rfl⟩
    rw [heq]
    exact hclosed_range.inter Metric.isClosed_closedBall
  have hcomp_img : IsCompact (Subtype.val '' Metric.closedBall (0 : P.range) 1) :=
    hK.of_isClosed_subset hclosed_img hsub
  have hcomp_ball : IsCompact (Metric.closedBall (0 : P.range) 1) :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hcomp_ball

/-! ### 3. Reflection embedding `U = 1 - 2P` from `modules a` onto `{U | star U = U}` -/

private lemma reflection_mem_cayley {m : ℤ} (a : Action m H) (skew : Bool)
    {P : Op} (hP : P ∈ modules a) :
    (1 - (2 : ℝ) • P : Op) ∈ cayley a skew := by
  rcases hP with ⟨⟨hidem, hstar⟩, hfin, hcommG, hcommGen⟩
  have hUstar : star (1 - (2 : ℝ) • P : Op) = 1 - (2 : ℝ) • P := by
    simp [star_sub, star_smul, hstar.star_eq]
  have hUsq : (1 - (2 : ℝ) • P : Op) * (1 - (2 : ℝ) • P) = 1 := by
    have hPP : P * P = P := hidem
    calc (1 - (2 : ℝ) • P) * (1 - (2 : ℝ) • P)
        = 1 - (2 : ℝ) • P - (2 : ℝ) • P + (4 : ℝ) • (P * P) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
          module
      _ = 1 := by
          rw [hPP]
          module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff, hUstar]
    exact ⟨hUsq, hUsq⟩
  · have hsub : ((1 - (2 : ℝ) • P : Op) - 1 : Op) = (-2 : ℝ) • P := by
      module
    rw [hsub]
    exact (isCompactOperator_of_finiteDimensional_range P hfin).smul (-2 : ℝ)
  · rw [hUstar]
    have hcomm : Commute a.grade (1 - (2 : ℝ) • P) := by
      have h1 : Commute a.grade (1 : Op) := Commute.one_right _
      have h2 : Commute a.grade ((2 : ℝ) • P) := hcommG.symm.smul_right 2
      exact h1.sub_right h2
    exact hcomm
  · intro i
    have hcomm : Commute (a.gen i) (1 - (2 : ℝ) • P) := by
      have h1 : Commute (a.gen i) (1 : Op) := Commute.one_right _
      have h2 : Commute (a.gen i) ((2 : ℝ) • P) := (hcommGen i).symm.smul_right 2
      exact h1.sub_right h2
    cases skew <;> simp [hUstar, hcomm.eq]

private lemma proj_of_selfAdjoint_cayley {m : ℤ} (a : Action m H) (skew : Bool)
    {U : Op} (hU : U ∈ cayley a skew) (hsa : star U = U) :
    ((2⁻¹ : ℝ) • (1 - U) : Op) ∈ modules a ∧
      (1 - (2 : ℝ) • ((2⁻¹ : ℝ) • (1 - U) : Op)) = U := by
  rcases hU with ⟨hunit, hcomp, hgrade, hgen⟩
  have hUsq : U * U = 1 := by
    have h1 := (Unitary.mem_iff.mp hunit).1
    rwa [hsa] at h1
  set P : Op := (2⁻¹ : ℝ) • (1 - U)
  have hPid : P * P = P := by
    dsimp only [P]
    calc (2⁻¹ : ℝ) • (1 - U) * ((2⁻¹ : ℝ) • (1 - U))
        = (4⁻¹ : ℝ) • (1 - U - U + U * U) := by
          simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
          module
      _ = (2⁻¹ : ℝ) • (1 - U) := by
          rw [hUsq]
          module
  have hPstar : star P = P := by
    dsimp only [P]
    simp [star_sub, star_smul, hsa]
  have hPcomp : IsCompactOperator (P : H → H) := by
    have hPeq : P = (-(2⁻¹ : ℝ)) • (U - 1) := by
      dsimp only [P]
      module
    rw [hPeq]
    exact hcomp.smul (-(2⁻¹ : ℝ))
  have hPfin : FiniteDimensional ℝ P.range :=
    finiteDimensional_range_of_isCompactOperator_idemp P hPcomp hPid
  have hPcommG : Commute P a.grade := by
    have hUcomm : U * a.grade = a.grade * U := by
      have := hgrade.symm
      rw [hsa] at this
      exact this
    change P * a.grade = a.grade * P
    dsimp only [P]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hUcomm]
  have hPcommGen : ∀ i, Commute P (a.gen i) := fun i => by
    have hUi : U * a.gen i = a.gen i * U := by
      have := (hgen i).symm
      cases skew <;> simp [hsa] at this <;> exact this
    change P * a.gen i = a.gen i * P
    dsimp only [P]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hUi]
  refine ⟨⟨⟨hPid, hPstar⟩, hPfin, hPcommG, hPcommGen⟩, ?_⟩
  dsimp only [P]
  module

private lemma exists_reflection_embedding {m : ℤ} (a : Action m H) (skew : Bool) :
    ∃ inclusion : C(modules a, cayley a skew),
      Topology.IsEmbedding inclusion ∧
      (∀ P, (inclusion P).val = 1 - (2 : ℝ) • P.val) ∧
      Set.range inclusion = {U | star U.val = U.val} := by
  let f : modules a → cayley a skew :=
    fun P => ⟨1 - (2 : ℝ) • P.val, reflection_mem_cayley a skew P.2⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub (continuous_subtype_val.const_smul (2 : ℝ))
  let inclusion : C(modules a, cayley a skew) := ⟨f, hf_cont⟩
  have hleft_cont : Continuous (fun U : cayley a skew => (2⁻¹ : ℝ) • (1 - U.val)) :=
    (continuous_const.sub continuous_subtype_val).const_smul (2⁻¹ : ℝ)
  have hinv_eq : ∀ P : modules a, (2⁻¹ : ℝ) • (1 - (inclusion P).val) = P.val := fun P => by
    change (2⁻¹ : ℝ) • (1 - (1 - (2 : ℝ) • P.val)) = P.val
    module
  have hemb : Topology.IsEmbedding inclusion := by
    have hinj : Function.Injective inclusion := fun P₁ P₂ heq => by
      apply Subtype.ext
      rw [← hinv_eq P₁, ← hinv_eq P₂, heq]
    refine Topology.IsEmbedding.mk ?_ hinj
    rw [Topology.isInducing_iff]
    apply le_antisymm
    · exact inclusion.continuous.le_induced
    · intro s hs
      have hpre : ((fun U : cayley a skew => (2⁻¹ : ℝ) • (1 - U.val)) ∘ inclusion) ⁻¹'
          (Subtype.val '' s) = s := by
        ext P
        simp only [Set.mem_preimage, Function.comp_apply, hinv_eq, Set.mem_image]
        exact ⟨fun ⟨Q, hQ, hQP⟩ => by rwa [← Subtype.ext hQP], fun hP => ⟨P, hP, rfl⟩⟩
      rcases isOpen_induced_iff.mp hs with ⟨t, ht, rfl⟩
      refine ⟨(fun U : cayley a skew => (2⁻¹ : ℝ) • (1 - U.val)) ⁻¹' t, ht.preimage hleft_cont, ?_⟩
      ext P
      simp [hinv_eq]
  refine ⟨inclusion, hemb, fun _ => rfl, ?_⟩
  ext ⟨U, hU⟩
  constructor
  · rintro ⟨⟨P, hP⟩, hPU⟩
    have hval : 1 - (2 : ℝ) • P = U := congrArg Subtype.val hPU
    change star U = U
    rw [← hval, star_sub, star_one, star_smul, star_trivial, hP.1.2]
  · intro hsa
    obtain ⟨hPmem, hPeq⟩ := proj_of_selfAdjoint_cayley a skew hU hsa
    exact ⟨⟨(2⁻¹ : ℝ) • (1 - U), hPmem⟩, Subtype.ext hPeq⟩

/-! ### 4. Generator-twist involution `Action m V → Action (-m) V` -/

private noncomputable def flipAction {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (a : Action m V) : Action (-m) V :=
  if hm : m = 0 then
    hm.symm ▸ (by simpa [hm] using a : Action (-m) V)
  else
    { grade := a.grade
      gen := fun i => a.grade * a.gen (i.cast (Int.natAbs_neg m))
      grade_star := a.grade_star
      grade_sq := a.grade_sq
      odd := fun i => by
        set e := a.gen (i.cast (Int.natAbs_neg m))
        have hodd : a.grade * e = -(e * a.grade) := a.odd (i.cast (Int.natAbs_neg m))
        have heg : e * a.grade = -(a.grade * e) := by
          have := congrArg Neg.neg hodd
          simpa using this.symm
        have hgsq := a.grade_sq
        calc a.grade * (a.grade * e)
            = (a.grade * a.grade) * e := (mul_assoc _ _ _).symm
          _ = e := by rw [hgsq, one_mul]
          _ = -((a.grade * a.grade) * (-e)) := by rw [hgsq, one_mul, neg_neg]
          _ = -(a.grade * (-(a.grade * e))) := by simp [mul_assoc]
          _ = -(a.grade * (e * a.grade)) := by rw [← heg]
          _ = -((a.grade * e) * a.grade) := by rw [mul_assoc]
      gen_star := fun i => by
        set e := a.gen (i.cast (Int.natAbs_neg m))
        have hodd := a.odd (i.cast (Int.natAbs_neg m))
        have hestar := a.gen_star (i.cast (Int.natAbs_neg m))
        rw [star_mul, a.grade_star, hestar]
        by_cases h0 : 0 ≤ m
        · have hneg : ¬ (0 ≤ -m) := by omega
          simp only [h0, hneg, ↓reduceIte]
          have : e * a.grade = -(a.grade * e) := by
            have := congrArg Neg.neg hodd
            simpa using this.symm
          exact this
        · have hneg : 0 ≤ -m := by omega
          simp only [h0, hneg, ↓reduceIte]
          rw [neg_mul]
          exact hodd.symm
      gen_sq := fun i => by
        set e := a.gen (i.cast (Int.natAbs_neg m))
        have hodd := a.odd (i.cast (Int.natAbs_neg m))
        have hesq := a.gen_sq (i.cast (Int.natAbs_neg m))
        have hgsq := a.grade_sq
        have hcalc : (a.grade * e) * (a.grade * e) = -(e * e) := by
          have heg : e * a.grade = -(a.grade * e) := by
            have := congrArg Neg.neg hodd
            simpa using this.symm
          calc (a.grade * e) * (a.grade * e)
              = a.grade * (e * a.grade) * e := by simp only [mul_assoc]
            _ = a.grade * (-(a.grade * e)) * e := by rw [heg]
            _ = -((a.grade * a.grade) * (e * e)) := by simp only [mul_neg, neg_mul, mul_assoc]
            _ = -(e * e) := by rw [hgsq, one_mul]
        rw [hcalc, hesq]
        by_cases h0 : 0 ≤ m
        · have hneg : ¬ (0 ≤ -m) := by omega
          simp only [h0, hneg, ↓reduceIte]
        · have hneg : 0 ≤ -m := by omega
          simp only [h0, hneg, ↓reduceIte, neg_neg]
      anticommute := fun i j hij => by
        have hij' : i.cast (Int.natAbs_neg m) ≠ j.cast (Int.natAbs_neg m) := by
          intro h
          apply hij
          exact Fin.ext (by simpa using congrArg Fin.val h)
        set ei := a.gen (i.cast (Int.natAbs_neg m))
        set ej := a.gen (j.cast (Int.natAbs_neg m))
        have hodd_i := a.odd (i.cast (Int.natAbs_neg m))
        have hodd_j := a.odd (j.cast (Int.natAbs_neg m))
        have hanti := a.anticommute _ _ hij'
        have hgsq := a.grade_sq
        have heig : ei * a.grade = -(a.grade * ei) := by
          have := congrArg Neg.neg hodd_i
          simpa using this.symm
        have hejg : ej * a.grade = -(a.grade * ej) := by
          have := congrArg Neg.neg hodd_j
          simpa using this.symm
        calc (a.grade * ei) * (a.grade * ej)
            = a.grade * (ei * a.grade) * ej := by simp only [mul_assoc]
          _ = a.grade * (-(a.grade * ei)) * ej := by rw [heig]
          _ = -((a.grade * a.grade) * (ei * ej)) := by simp only [mul_neg, neg_mul, mul_assoc]
          _ = -(ei * ej) := by rw [hgsq, one_mul]
          _ = ej * ei := by rw [hanti, neg_neg]
          _ = -(-((a.grade * a.grade) * (ej * ei))) := by rw [hgsq, one_mul, neg_neg]
          _ = -(a.grade * (-(a.grade * ej)) * ei) := by simp only [mul_neg, neg_mul, mul_assoc]
          _ = -(a.grade * (ej * a.grade) * ei) := by rw [hejg]
          _ = -((a.grade * ej) * (a.grade * ei)) := by simp only [mul_assoc] }

private lemma flipAction_grade {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (a : Action m V) :
    (flipAction a).grade = a.grade := by
  by_cases hm : m = 0
  · subst hm
    unfold flipAction
    simp
  · unfold flipAction
    rw [dif_neg hm]

private lemma flipAction_gen {m : ℤ} (hm : m ≠ 0) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (a : Action m V) (i : Fin (-m).natAbs) :
    (flipAction a).gen i = a.grade * a.gen (i.cast (Int.natAbs_neg m)) := by
  unfold flipAction
  rw [dif_neg hm]

private lemma cayley_flipAction_true_eq_false {m : ℤ} (a : Action m H) :
    cayley (flipAction a) true = cayley a false := by
  ext U
  by_cases hm : m = 0
  · subst hm
    have hfl : flipAction a = a := by
      unfold flipAction
      simp
    rw [hfl]
    simp only [cayley, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3, fun i => Fin.elim0 i⟩
    · rintro ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3, fun i => Fin.elim0 i⟩
  · simp only [cayley, Set.mem_ofPred_eq, flipAction_grade, ↓reduceIte, Bool.false_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun j => ?_⟩
      let i : Fin (-m).natAbs := j.cast (Int.natAbs_neg m).symm
      have hi := h4 i
      rw [flipAction_gen hm a i] at hi
      have hcast : i.cast (Int.natAbs_neg m) = j := Fin.ext rfl
      rw [hcast] at hi
      calc a.gen j * U
          = (a.grade * a.grade) * (a.gen j * U) := by rw [a.grade_sq, one_mul]
        _ = a.grade * ((a.grade * a.gen j) * U) := by simp only [mul_assoc]
        _ = a.grade * (star U * (a.grade * a.gen j)) := by rw [hi]
        _ = a.grade * ((star U * a.grade) * a.gen j) := by simp only [mul_assoc]
        _ = a.grade * ((a.grade * U) * a.gen j) := by rw [← h3]
        _ = (a.grade * a.grade) * (U * a.gen j) := by simp only [mul_assoc]
        _ = U * a.gen j := by rw [a.grade_sq, one_mul]
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun i => ?_⟩
      rw [flipAction_gen hm a i]
      set j := i.cast (Int.natAbs_neg m)
      calc (a.grade * a.gen j) * U
          = a.grade * (a.gen j * U) := mul_assoc _ _ _
        _ = a.grade * (U * a.gen j) := by rw [h4 j]
        _ = (a.grade * U) * a.gen j := (mul_assoc _ _ _).symm
        _ = (star U * a.grade) * a.gen j := by rw [h3]
        _ = star U * (a.grade * a.gen j) := mul_assoc _ _ _

private lemma stable_flipAction {m : ℤ} {a : Action m H} (ha : Stable a) :
    Stable (flipAction a) := by
  by_cases hm : m = 0
  · subst hm
    have hfl : flipAction a = a := by
      unfold flipAction
      simp
    rwa [hfl]
  · intro k b
    let b' : Action (-(-m)) (EuclideanSpace ℝ (Fin k)) := flipAction b
    have hnegneg : -(-m) = m := neg_neg m
    let b'' : Action m (EuclideanSpace ℝ (Fin k)) := hnegneg ▸ b'
    obtain ⟨f, hf_grade, hf_gen⟩ := ha k b''
    have hb''_grade : b''.grade = b.grade := by
      change (hnegneg ▸ b').grade = b.grade
      have h1 : ∀ (m₁ m₂ : ℤ) (heq : m₁ = m₂) (c : Action m₁ (EuclideanSpace ℝ (Fin k))),
          (heq ▸ c).grade = c.grade := by
        rintro _ _ rfl _; rfl
      rw [h1 (-(-m)) m hnegneg b', flipAction_grade]
    refine ⟨f, ?_, ?_⟩
    · intro v
      rw [flipAction_grade, ← hb''_grade]
      exact hf_grade v
    · intro i v
      rw [flipAction_gen hm a i]
      have hgen_cast : ∀ (m₁ m₂ : ℤ) (heq : m₁ = m₂) (c : Action m₁ (EuclideanSpace ℝ (Fin k)))
          (j : Fin m₂.natAbs),
          (heq ▸ c).gen j = c.gen (j.cast (congrArg Int.natAbs heq.symm)) := by
        rintro _ _ rfl _ _; rfl
      let j : Fin m.natAbs := i.cast (Int.natAbs_neg m)
      have hfj := hf_gen j v
      rw [hgen_cast (-(-m)) m hnegneg b' j] at hfj
      have hm' : -m ≠ 0 := neg_ne_zero.mpr hm
      dsimp only [b'] at hfj
      rw [flipAction_gen hm' b] at hfj
      have hidx : (j.cast (congrArg Int.natAbs hnegneg.symm)).cast (Int.natAbs_neg (-m)) = i :=
        Fin.ext rfl
      rw [hidx] at hfj
      have hbg : f (b.grade (b.gen i v)) = a.grade (f (b.gen i v)) := by
        rw [← hb''_grade]
        exact hf_grade (b.gen i v)
      have hleft : a.grade (a.grade (f (b.gen i v))) = f (b.gen i v) := by
        exact congrArg (fun T : Op => T (f (b.gen i v))) a.grade_sq
      have hright : a.grade (f ((b.grade * b.gen i) v)) = a.grade (a.gen j (f v)) :=
        congrArg a.grade hfj
      have hb_comp : f ((b.grade * b.gen i) v) = f (b.grade (b.gen i v)) := rfl
      rw [hb_comp, hbg, hleft] at hright
      exact hright

/-! ### 5. Periodicity modulo 8 for `d = 0` (`KO`) and `d = 4` (`KSp`) -/

private lemma he_genLoop_congr {X : Type} [TopologicalSpace X] {base : fred}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h : Nonempty (ContinuousMap.HomotopyEquiv X (GenLoop (Fin k₁) fred base))) :
    Nonempty (ContinuousMap.HomotopyEquiv X (GenLoop (Fin k₂) fred base)) := by
  subst hk
  exact h

private lemma ko_neg_he_of_shift {base : fred} {n d : ℤ} (hd : d = 0 ∨ d = 4)
    {X : Type} [TopologicalSpace X]
    (h : Nonempty (ContinuousMap.HomotopyEquiv X (KO base (-(n + d))))) :
    Nonempty (ContinuousMap.HomotopyEquiv X (KO base (-n + d))) := by
  have hmod : (-(-(n + d))) % 8 = (-(-n + d)) % 8 := by
    rcases hd with rfl | rfl <;> omega
  exact he_genLoop_congr (congrArg Int.toNat hmod) h

/-! ### Hypotheses and main reduction -/

/-- For every `m : ℤ`, there exists a stable graded real Clifford representation on `ℓ²(ℕ, ℝ)`. -/
def H1 : Prop :=
  ∀ m : ℤ, ∃ a : Action m H, Stable a

/-- Atiyah–Singer / Hohnhold–Stolz–Teichner Cayley model: for any stable `a : Action m H` and
basepoint `base = 1 ∈ fred`, `cayley a true` is homotopy equivalent to `KO base m`. -/
def H2 : Prop :=
  ∀ (base : fred), base.val = 1 →
    ∀ (m : ℤ) (a : Action m H), Stable a →
      Nonempty (ContinuousMap.HomotopyEquiv (cayley a true) (KO base m))

theorem main : H1 → H2 → type_of% @OMA.S_mo_62654.main := by
  intro h1 h2
  let base : fred := ⟨1, isFredholm_one⟩
  refine ⟨base, rfl, ?_⟩
  intro n d hd
  obtain ⟨a, ha⟩ := h1 (n + d)
  refine ⟨a, ha, ?_, ?_⟩
  · exact ⟨h2 base rfl (n + d) a ha, exists_reflection_embedding a true⟩
  · refine ⟨?_, exists_reflection_embedding a false⟩
    have hfl_he : Nonempty (ContinuousMap.HomotopyEquiv (cayley (flipAction a) true)
        (KO base (-(n + d)))) :=
      h2 base rfl (-(n + d)) (flipAction a) (stable_flipAction ha)
    rw [cayley_flipAction_true_eq_false a] at hfl_he
    exact ko_neg_he_of_shift hd hfl_he

end OMA.R_mo_62654_R1
