import OMAStatements.S_mo_162066_c2

open Matrix Filter Topology

namespace OMA_mo_162066_c2_aux

open OMA.S_mo_162066_c2

lemma inv_comm_of_comm {q : ℕ} {Q g : Matrix (Fin q) (Fin q) ℂ}
    (hQ : IsUnit Q.det) (hc : g * Q = Q * g) : g * Q⁻¹ = Q⁻¹ * g := by
  calc g * Q⁻¹ = Q⁻¹ * (Q * g) * Q⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
    _ = Q⁻¹ * (g * Q) * Q⁻¹ := by rw [← hc]
    _ = Q⁻¹ * g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]

lemma inv_eq_of_mul_eq_one {q : ℕ} {g h : Matrix (Fin q) (Fin q) ℂ}
    (hgh : g * h = 1) : IsUnit g.det ∧ g⁻¹ = h := by
  have hdet : IsUnit g.det := isUnit_iff_exists_inv.mpr ⟨h.det, by
    rw [← Matrix.det_mul, hgh, Matrix.det_one]⟩
  refine ⟨hdet, ?_⟩
  calc g⁻¹ = g⁻¹ * (g * h) := by rw [hgh, Matrix.mul_one]
    _ = h := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

lemma continuous_matrix_det {q : ℕ} : Continuous (Matrix.det : Matrix (Fin q) (Fin q) ℂ → ℂ) :=
  continuous_id.matrix_det

lemma continuous_matrix_inv_on {α : Type*} [TopologicalSpace α] {q : ℕ}
    (f : α → Matrix (Fin q) (Fin q) ℂ) (hf : Continuous f) (hu : ∀ a, IsUnit (f a).det) :
    Continuous fun a => (f a)⁻¹ := by
  have hrew : (fun a => (f a)⁻¹) = fun a => ((f a).det)⁻¹ • (f a).adjugate := by
    ext a i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    simp [Ring.inverse_eq_inv']
  rw [hrew]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun a => ((f a).det)⁻¹ * (f a).adjugate i j
  refine Continuous.mul ?_ ?_
  · exact (continuous_matrix_det.comp hf).inv₀ fun a => isUnit_iff_ne_zero.mp (hu a)
  · simp_rw [Matrix.adjugate_apply]
    exact continuous_matrix_det.comp (continuous_pi fun r => continuous_pi fun c => by
      by_cases hr : r = j
      · subst hr; simpa [Matrix.updateRow_self] using continuous_const
      · rw [show (fun a => Matrix.updateRow (f a) j (Pi.single i 1) r c) = fun a => f a r c from by ext a; exact congr_fun (Matrix.updateRow_ne hr) c]; exact (continuous_apply c).comp ((continuous_apply r).comp hf))

lemma part1 {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ)
    (A0 : Matrix (Fin p) (Fin q) ℂ) (B0 : Matrix (Fin q) (Fin p) ℂ)
    (hQ : IsUnit Q.det) (hAB0 : (A0, B0) ∈ solVariety P Q) :
    Function.Injective A0.mulVec ∧ Function.Surjective B0.mulVec ∧
    (∃ e : centUnits Q ≃ₜ solVariety P Q,
      (∀ g : centUnits Q, (e g).1 = (A0 * g.1, g.1⁻¹ * B0)) ∧
      (∀ ab : solVariety P Q, (e.symm ab).1 = B0 * ab.1.1 * Q⁻¹)) ∧
    IsOpen {g : centSubmodule Q | IsUnit g.1.det} ∧
    Dense {g : centSubmodule Q | IsUnit g.1.det} := by
  have hP0 : P = A0 * B0 := hAB0.1
  have hQ0 : Q = B0 * A0 := hAB0.2
  have hinj : Function.Injective A0.mulVec := fun x y hxy => by
    have h1 : Q.mulVec x = Q.mulVec y := by
      rw [hQ0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    have h2 := congr_arg Q⁻¹.mulVec h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ] using h2
  have hsurj : Function.Surjective B0.mulVec := fun y =>
    ⟨A0.mulVec (Q⁻¹.mulVec y), by
      rw [Matrix.mulVec_mulVec, ← hQ0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]⟩
  have hfwd_mem : ∀ g : centUnits Q, (A0 * g.1, g.1⁻¹ * B0) ∈ solVariety P Q := by
    rintro ⟨g, hg, hgc⟩
    dsimp only
    constructor
    · calc P = A0 * B0 := hP0
        _ = A0 * (g * g⁻¹) * B0 := by rw [Matrix.mul_nonsing_inv _ hg, Matrix.mul_one]
        _ = (A0 * g) * (g⁻¹ * B0) := by simp only [Matrix.mul_assoc]
    · calc Q = g⁻¹ * (g * Q) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg, Matrix.one_mul]
        _ = g⁻¹ * (Q * g) := by rw [hgc]
        _ = (g⁻¹ * B0) * (A0 * g) := by rw [hQ0]; simp only [Matrix.mul_assoc]
  have hinv_mem : ∀ ab : solVariety P Q, B0 * ab.1.1 * Q⁻¹ ∈ centUnits Q := by
    rintro ⟨⟨A, B⟩, hPab, hQab⟩
    dsimp only
    let g := B0 * A * Q⁻¹
    let h := Q⁻¹ * B * A0
    have hgc : g * Q = Q * g := by
      have hl : g * Q = B0 * A := by
        dsimp only [g]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
      have hr : Q * g = B0 * A := by
        calc Q * g = (B0 * A0) * (B0 * A * Q⁻¹) := by dsimp only [g]; rw [← hQ0]
          _ = B0 * (A0 * B0) * A * Q⁻¹ := by simp only [Matrix.mul_assoc]
          _ = B0 * (A * B) * A * Q⁻¹ := by rw [← hP0, hPab]
          _ = B0 * A * (B * A) * Q⁻¹ := by simp only [Matrix.mul_assoc]
          _ = B0 * A := by rw [← hQab, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
      rw [hl, hr]
    have hba_c : (B * A0) * Q = Q * (B * A0) := by
      calc (B * A0) * Q = B * (A0 * B0) * A0 := by rw [hQ0]; simp only [Matrix.mul_assoc]
        _ = B * (A * B) * A0 := by rw [← hP0, hPab]
        _ = Q * (B * A0) := by rw [hQab]; simp only [Matrix.mul_assoc]
    have hgh : g * h = 1 := by
      have hcomm1 : (B0 * A) * Q⁻¹ = Q⁻¹ * (B0 * A) := inv_comm_of_comm hQ (by
        calc (B0 * A) * Q = B0 * A * (B * A) := by rw [hQab]
          _ = B0 * (A * B) * A := by simp only [Matrix.mul_assoc]
          _ = B0 * (A0 * B0) * A := by rw [← hPab, hP0]
          _ = Q * (B0 * A) := by rw [hQ0]; simp only [Matrix.mul_assoc])
      have hcomm2 : (B * A0) * Q⁻¹ = Q⁻¹ * (B * A0) := inv_comm_of_comm hQ hba_c
      calc g * h = ((B0 * A) * Q⁻¹) * (Q⁻¹ * (B * A0)) := by
              dsimp only [g, h]; simp only [Matrix.mul_assoc]
        _ = (Q⁻¹ * (B0 * A)) * ((B * A0) * Q⁻¹) := by rw [hcomm1, ← hcomm2]
        _ = Q⁻¹ * B0 * (A * B) * A0 * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * (B0 * A0) * (B0 * A0) * Q⁻¹ := by rw [← hPab, hP0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← hQ0, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul, Matrix.mul_nonsing_inv _ hQ]
    exact ⟨(inv_eq_of_mul_eq_one hgh).1, hgc⟩
  have hleft : ∀ g : centUnits Q, B0 * (A0 * g.1) * Q⁻¹ = g.1 := by
    rintro ⟨g, hg, hgc⟩
    dsimp only
    calc B0 * (A0 * g) * Q⁻¹ = Q * g * Q⁻¹ := by rw [hQ0, ← Matrix.mul_assoc]
      _ = g * Q * Q⁻¹ := by rw [hgc]
      _ = g := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
  have hright : ∀ ab : solVariety P Q,
      (A0 * (B0 * ab.1.1 * Q⁻¹), (B0 * ab.1.1 * Q⁻¹)⁻¹ * B0) = ab.1 := by
    rintro ⟨⟨A, B⟩, hPab, hQab⟩
    dsimp only
    have h1 : A0 * (B0 * A * Q⁻¹) = A := by
      calc A0 * (B0 * A * Q⁻¹) = (A0 * B0) * A * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A * (B * A) * Q⁻¹ := by rw [← hP0, hPab]; simp only [Matrix.mul_assoc]
        _ = A := by rw [← hQab, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
    have h2 : (B0 * A * Q⁻¹)⁻¹ * B0 = B := by
      have hg : B0 * A * Q⁻¹ ∈ centUnits Q := hinv_mem ⟨(A, B), hPab, hQab⟩
      have heq_mul : (B0 * A * Q⁻¹) * B = B0 := by
        have hc : (B0 * A) * Q⁻¹ = Q⁻¹ * (B0 * A) := inv_comm_of_comm hQ (by
          calc (B0 * A) * Q = B0 * A * (B * A) := by rw [hQab]
            _ = B0 * (A * B) * A := by simp only [Matrix.mul_assoc]
            _ = B0 * (A0 * B0) * A := by rw [← hPab, hP0]
            _ = Q * (B0 * A) := by rw [hQ0]; simp only [Matrix.mul_assoc])
        rw [hc]
        calc Q⁻¹ * (B0 * A) * B = Q⁻¹ * B0 * (A * B) := by simp only [Matrix.mul_assoc]
          _ = Q⁻¹ * (B0 * A0) * B0 := by rw [← hPab, hP0]; simp only [Matrix.mul_assoc]
          _ = B0 := by rw [← hQ0, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
      calc (B0 * A * Q⁻¹)⁻¹ * B0 = (B0 * A * Q⁻¹)⁻¹ * ((B0 * A * Q⁻¹) * B) := by rw [heq_mul]
        _ = B := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg.1, Matrix.one_mul]
    exact Prod.ext h1 h2
  let e : centUnits Q ≃ₜ solVariety P Q :=
    { toFun := fun g => ⟨(A0 * g.1, g.1⁻¹ * B0), hfwd_mem g⟩
      invFun := fun ab => ⟨B0 * ab.1.1 * Q⁻¹, hinv_mem ab⟩
      left_inv := fun g => Subtype.ext (hleft g)
      right_inv := fun ab => Subtype.ext (hright ab)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.matrix_mul continuous_subtype_val).prodMk
          ((continuous_matrix_inv_on (fun g : centUnits Q => g.1) continuous_subtype_val fun g => g.2.1).matrix_mul continuous_const)) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.matrix_mul (continuous_fst.comp continuous_subtype_val)).matrix_mul continuous_const) _ }
  have hopen : IsOpen {g : centSubmodule Q | IsUnit g.1.det} := by
    have : {g : centSubmodule Q | IsUnit g.1.det} = (fun g : centSubmodule Q => g.1.det) ⁻¹' {z : ℂ | z ≠ 0} := by
      ext g; simp [isUnit_iff_ne_zero]
    rw [this]
    exact isOpen_ne.preimage (continuous_matrix_det.comp continuous_subtype_val)
  have hdense : Dense {g : centSubmodule Q | IsUnit g.1.det} := by
    intro g
    rw [mem_closure_iff]
    intro U hU hgU
    let γ : ℂ → centSubmodule Q := fun t =>
      ⟨g.1 + t • ((1 : Matrix (Fin q) (Fin q) ℂ) - g.1),
        (centSubmodule Q).add_mem g.2 ((centSubmodule Q).smul_mem t
          ((centSubmodule Q).sub_mem (by change 1 * Q = Q * 1; simp) g.2))⟩
    have hγ_cont : Continuous γ := Continuous.subtype_mk
      (continuous_pi fun i => continuous_pi fun j =>
        continuous_const.add (continuous_id.mul continuous_const)) _
    have h0 : γ 0 ∈ U := by simpa [γ] using hgU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) 0 h0
    let M : Matrix (Fin q) (Fin q) (Polynomial ℂ) := Matrix.of fun i j =>
      Polynomial.C (g.1 i j) + Polynomial.X * Polynomial.C (((1 : Matrix (Fin q) (Fin q) ℂ) - g.1) i j)
    let p : Polynomial ℂ := M.det
    have hp_eval : ∀ t : ℂ, p.eval t = (g.1 + t • ((1 : Matrix (Fin q) (Fin q) ℂ) - g.1)).det := fun t => by
      change (Polynomial.evalRingHom t) M.det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      simp [M, Matrix.add_apply, Matrix.smul_apply]
    have hp_ne : p ≠ 0 := fun h0 => by
      have h1 := hp_eval 1
      rw [h0, Polynomial.eval_zero, one_smul, add_sub_cancel, Matrix.det_one] at h1
      exact one_ne_zero h1.symm
    have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (Metric.ball (0 : ℂ) ε).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)) ?_ ?_
      · intro a b hab
        have hr : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) := Complex.ofReal_injective hab
        have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
        field_simp [hε.ne', ha.ne', hb.ne'] at hr
        exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
      · intro k
        have hpos : (0 : ℝ) ≤ ε / ((k : ℝ) + 2) := by positivity
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hpos]
        exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨t, ht_ball, ht_not⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨γ t, hball ht_ball, ?_⟩
    change IsUnit (g.1 + t • ((1 : Matrix (Fin q) (Fin q) ℂ) - g.1)).det
    rw [← hp_eval t, isUnit_iff_ne_zero]
    intro hev
    exact ht_not (by simp [Polynomial.mem_roots hp_ne, hev])
  exact ⟨hinj, hsurj, ⟨e, fun _ => rfl, fun _ => rfl⟩, hopen, hdense⟩

abbrev padEquiv {p q : ℕ} (hqp : q ≤ p) : Fin q ⊕ Fin (p - q) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hqp))

def padA {p q : ℕ} (hqp : q ≤ p) : Matrix (Fin p) (Fin q) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) ℂ) (0 : Matrix (Fin q) (Fin (p - q)) ℂ)
    (0 : Matrix (Fin (p - q)) (Fin q) ℂ) (0 : Matrix (Fin (p - q)) (Fin (p - q)) ℂ)).submatrix
    (padEquiv hqp).symm Sum.inl

def padB {p q : ℕ} (hqp : q ≤ p) : Matrix (Fin q) (Fin p) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) ℂ) (0 : Matrix (Fin q) (Fin (p - q)) ℂ)
    (0 : Matrix (Fin (p - q)) (Fin q) ℂ) (0 : Matrix (Fin (p - q)) (Fin (p - q)) ℂ)).submatrix
    Sum.inl (padEquiv hqp).symm

lemma padZero_factor {p q : ℕ} (hqp : q ≤ p) (Q : Matrix (Fin q) (Fin q) ℂ) :
    padZero hqp Q = padA hqp * (Q * padB hqp) ∧ Q = (Q * padB hqp) * padA hqp := by
  have hQB : ∀ (k : Fin q) (j : Fin p), (Q * padB hqp) k j =
      match (padEquiv hqp).symm j with
      | Sum.inl j1 => Q k j1
      | Sum.inr _ => 0 := by
    intro k j
    rw [Matrix.mul_apply]
    rcases hj : (padEquiv hqp).symm j with j1 | j2
    · simp only [padB, Matrix.submatrix_apply, hj, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      simp
    · simp only [padB, Matrix.submatrix_apply, hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero]
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    simp only [padZero, Matrix.reindex_apply, Matrix.submatrix_apply, padA]
    simp_rw [hQB]
    rcases hi : (padEquiv hqp).symm i with i1 | i2 <;> rcases hj : (padEquiv hqp).symm j with j1 | j2 <;>
      simp [Matrix.one_apply]
  · have hBA : padB hqp * padA hqp = 1 := by
      ext r s
      rw [Matrix.mul_apply, ← Equiv.sum_comp (padEquiv hqp), Fintype.sum_sum_type]
      simp [padB, padA, Matrix.one_apply]
    rw [Matrix.mul_assoc, hBA, Matrix.mul_one]

lemma part2 {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ)
    (hQ : IsUnit Q.det) :
    (solVariety P Q).Nonempty ↔
      ∃ (hqp : q ≤ p) (S : Matrix (Fin p) (Fin p) ℂ),
        IsUnit S.det ∧ P = S * padZero hqp Q * S⁻¹ := by
  constructor
  · rintro ⟨⟨A, B⟩, hP, hQeq⟩
    dsimp only at hP hQeq
    have hinj : Function.Injective A.mulVec := (part1 P Q A B hQ ⟨hP, hQeq⟩).1
    have hqp : q ≤ p := by
      have hle := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) hinj
      simpa using hle
    have hrange_dim : Module.finrank ℂ (LinearMap.range A.mulVecLin) = q := by
      have := LinearMap.finrank_range_of_inj (f := A.mulVecLin) hinj
      simpa using this
    let W := LinearMap.range A.mulVecLin
    let K := LinearMap.ker B.mulVecLin
    have hcompl : IsCompl W K := by
      rw [isCompl_iff]
      constructor
      · rw [Submodule.disjoint_def]
        rintro _ ⟨x, rfl⟩ hxK
        have : Q.mulVec x = 0 := by rw [hQeq, ← Matrix.mulVec_mulVec]; exact hxK
        have hx0 : x = 0 := by
          have := congr_arg Q⁻¹.mulVec this
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ] using this
        simp [hx0]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        let w := A.mulVec (Q⁻¹.mulVec (B.mulVec v))
        refine Submodule.mem_sup.mpr ⟨w, ⟨Q⁻¹.mulVec (B.mulVec v), rfl⟩, v - w, ?_, add_sub_cancel _ _⟩
        change B.mulVec (v - w) = 0
        rw [Matrix.mulVec_sub]
        have : B.mulVec w = B.mulVec v := by
          dsimp only [w]
          rw [Matrix.mulVec_mulVec, ← hQeq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
        rw [this, sub_self]
    have hK_dim : Module.finrank ℂ K = p - q := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      change Module.finrank ℂ W + Module.finrank ℂ K = Module.finrank ℂ (Fin p → ℂ) at hadd
      rw [hrange_dim, Module.finrank_fin_fun] at hadd
      omega
    let bK : Module.Basis (Fin (p - q)) ℂ K := Module.finBasisOfFinrankEq ℂ K hK_dim
    let e : Fin q ⊕ Fin (p - q) ≃ Fin p := padEquiv hqp
    let S : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j =>
      match e.symm j with
      | Sum.inl k => A i k
      | Sum.inr l => (bK l).1 i
    let projK (k : Fin p) : K :=
      ⟨Pi.single k 1 - A.mulVec ((Q⁻¹ * B).mulVec (Pi.single k 1)), by
        change B.mulVec (Pi.single k 1 - A.mulVec ((Q⁻¹ * B).mulVec (Pi.single k 1))) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc, ← hQeq, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, sub_self]⟩
    let Tmat : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j =>
      match e.symm i with
      | Sum.inl k => (Q⁻¹ * B) k j
      | Sum.inr l => bK.repr (projK j) l
    have hTS : Tmat * S = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      rcases hi : e.symm i with i1 | i2 <;> rcases hj : e.symm j with j1 | j2
      · have heq : (i = j) ↔ (i1 = j1) :=
          ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inl.inj hj,
           fun h => by subst h; exact e.symm.injective (hi.trans hj.symm)⟩
        simp only [Tmat, S, Matrix.of_apply, hi, hj, heq]
        calc ∑ k : Fin p, (Q⁻¹ * B) i1 k * A k j1 = ((Q⁻¹ * B) * A) i1 j1 := Matrix.mul_apply.symm
          _ = (Q⁻¹ * (B * A)) i1 j1 := by rw [Matrix.mul_assoc]
          _ = (1 : Matrix (Fin q) (Fin q) ℂ) i1 j1 := by rw [← hQeq, Matrix.nonsing_inv_mul _ hQ]
          _ = if i1 = j1 then 1 else 0 := Matrix.one_apply
      · have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp only [Tmat, S, Matrix.of_apply, hi, hj, hne, ↓reduceIte]
        have hBK : B.mulVec (bK j2).1 = 0 := (bK j2).2
        calc ∑ k : Fin p, (Q⁻¹ * B) i1 k * (bK j2).1 k = ((Q⁻¹ * B).mulVec (bK j2).1) i1 := rfl
          _ = (Q⁻¹.mulVec (B.mulVec (bK j2).1)) i1 := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hBK, Matrix.mulVec_zero]; rfl
      · have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp only [Tmat, S, Matrix.of_apply, hi, hj, hne, ↓reduceIte]
        have hsum_eq : ∑ k : Fin p, (bK.repr (projK k)) i2 * A k j1 =
            (bK.repr (∑ k : Fin p, A k j1 • projK k)) i2 := by
          simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hzero_vec : (∑ k : Fin p, A k j1 • projK k : K) = 0 := by
          ext r
          have h1 : ∑ k : Fin p, A k j1 • (Pi.single k 1 : Fin p → ℂ) = A.mulVec (Pi.single j1 1) := by
            ext r'; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          have hv : (∑ k : Fin p, A k j1 • projK k : K).1 = 0 := by
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, projK, smul_sub, Finset.sum_sub_distrib, h1]
            have h2 : ∑ k : Fin p, A k j1 • A.mulVec ((Q⁻¹ * B).mulVec (Pi.single k 1)) =
                A.mulVec ((Q⁻¹ * B).mulVec (A.mulVec (Pi.single j1 1))) := by
              rw [← h1]
              change _ = A.mulVecLin ((Q⁻¹ * B).mulVecLin _)
              rw [map_sum, map_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul]; rfl
            rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc A (Q⁻¹ * B) A, Matrix.mul_assoc Q⁻¹ B A,
                ← hQeq, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one, sub_self]
          exact congr_fun hv r
        rw [hsum_eq, hzero_vec, map_zero, Finsupp.zero_apply]
      · have heq : (i = j) ↔ (i2 = j2) :=
          ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inr.inj hj,
           fun h => by subst h; exact e.symm.injective (hi.trans hj.symm)⟩
        simp only [Tmat, S, Matrix.of_apply, hi, hj, heq]
        have hsum_eq : ∑ k : Fin p, (bK.repr (projK k)) i2 * (bK j2).1 k =
            (bK.repr (∑ k : Fin p, (bK j2).1 k • projK k)) i2 := by
          simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hvec : (∑ k : Fin p, (bK j2).1 k • projK k : K) = bK j2 := by
          ext r
          have h1 : ∑ k : Fin p, (bK j2).1 k • (Pi.single k 1 : Fin p → ℂ) = (bK j2).1 := by
            ext r'; simp [Pi.single_apply]
          have hv : (∑ k : Fin p, (bK j2).1 k • projK k : K).1 = (bK j2).1 := by
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, projK, smul_sub, Finset.sum_sub_distrib, h1]
            have h2 : ∑ k : Fin p, (bK j2).1 k • A.mulVec ((Q⁻¹ * B).mulVec (Pi.single k 1)) =
                A.mulVec ((Q⁻¹ * B).mulVec (bK j2).1) := by
              calc ∑ k : Fin p, (bK j2).1 k • A.mulVec ((Q⁻¹ * B).mulVec (Pi.single k 1))
                  = ∑ k : Fin p, A.mulVecLin ((Q⁻¹ * B).mulVecLin ((bK j2).1 k • (Pi.single k 1 : Fin p → ℂ))) := by
                      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul]; rfl
                _ = A.mulVecLin ((Q⁻¹ * B).mulVecLin (∑ k : Fin p, (bK j2).1 k • (Pi.single k 1 : Fin p → ℂ))) := by
                      rw [map_sum, map_sum]
                _ = A.mulVec ((Q⁻¹ * B).mulVec (bK j2).1) := by rw [h1]; rfl
            have hQB0 : (Q⁻¹ * B).mulVec (bK j2).1 = 0 := by
              rw [← Matrix.mulVec_mulVec, show B.mulVec (bK j2).1 = 0 from (bK j2).2, Matrix.mulVec_zero]
            rw [h2, hQB0, Matrix.mulVec_zero, sub_zero]
          exact congr_fun hv r
        rw [hsum_eq, hvec, bK.repr_self, Finsupp.single_apply]
        by_cases h : i2 = j2 <;> simp [h, Ne.symm]
    have hSdet : IsUnit S.det := isUnit_iff_exists_inv'.mpr ⟨Tmat.det, by
      rw [← Matrix.det_mul, hTS, Matrix.det_one]⟩
    refine ⟨hqp, S, hSdet, ?_⟩
    have hPS : P * S = S * padZero hqp Q := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rcases hj : e.symm j with j1 | j2
      · have hl : ∑ k : Fin p, P i k * S k j = (A * Q) i j1 := by
          calc ∑ k : Fin p, P i k * S k j = ∑ k : Fin p, P i k * A k j1 := by
                refine Finset.sum_congr rfl fun k _ => by simp only [S, Matrix.of_apply, hj]
            _ = (P * A) i j1 := Matrix.mul_apply.symm
            _ = (A * (B * A)) i j1 := by rw [hP, Matrix.mul_assoc]
            _ = (A * Q) i j1 := by rw [← hQeq]
        rw [hl, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        simp only [S, padZero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
        have hsum_r : ∑ x : Fin (p - q), (match e.symm (e (Sum.inr x)) with | Sum.inl k => A i k | Sum.inr l => (bK l).1 i) *
            (Matrix.fromBlocks Q 0 0 0) (e.symm (e (Sum.inr x))) (e.symm j) = 0 := by
          refine Finset.sum_eq_zero fun x _ => by rw [Equiv.symm_apply_apply, hj]; simp
        have hsum_l : ∑ x : Fin q, (match e.symm (e (Sum.inl x)) with | Sum.inl k => A i k | Sum.inr l => (bK l).1 i) *
            (Matrix.fromBlocks Q 0 0 0) (e.symm (e (Sum.inl x))) (e.symm j) = (A * Q) i j1 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => by rw [Equiv.symm_apply_apply, hj]; simp
        exact (add_zero _).symm.trans (congr_arg₂ (· + ·) hsum_l.symm hsum_r.symm)
      · have hl : ∑ k : Fin p, P i k * S k j = 0 := by
          have : P.mulVec (bK j2).1 = 0 := by
            rw [hP, ← Matrix.mulVec_mulVec, show B.mulVec (bK j2).1 = 0 from (bK j2).2, Matrix.mulVec_zero]
          simpa [S, hj, Matrix.mulVec, dotProduct] using congr_fun this i
        rw [hl, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        simp only [padZero, Matrix.reindex_apply, Matrix.submatrix_apply]
        have h1 : ∑ x : Fin q, S i (e (Sum.inl x)) * (Matrix.fromBlocks Q 0 0 0) (e.symm (e (Sum.inl x))) (e.symm j) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [Equiv.symm_apply_apply, hj]; simp
        have h2 : ∑ x : Fin (p - q), S i (e (Sum.inr x)) * (Matrix.fromBlocks Q 0 0 0) (e.symm (e (Sum.inr x))) (e.symm j) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [Equiv.symm_apply_apply, hj]; simp
        rw [h1, h2, add_zero]
    calc P = P * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one]
      _ = S * padZero hqp Q * S⁻¹ := by rw [← Matrix.mul_assoc, hPS]
  · rintro ⟨hqp, S, hS, hP⟩
    obtain ⟨hpf, hqf⟩ := padZero_factor hqp Q
    refine ⟨(S * padA hqp, Q * padB hqp * S⁻¹), ?_, ?_⟩
    · rw [hP, hpf]; simp only [Matrix.mul_assoc]
    · calc Q = Q * padB hqp * padA hqp := hqf
        _ = (Q * padB hqp * S⁻¹) * (S * padA hqp) := by
            rw [Matrix.mul_assoc (Q * padB hqp) S⁻¹ (S * padA hqp), ← Matrix.mul_assoc S⁻¹ S (padA hqp),
                Matrix.nonsing_inv_mul _ hS, Matrix.one_mul]

lemma jordanBlock_comm_ne {k l : ℕ} {a c : ℂ} (hac : a ≠ c)
    (X : Matrix (Fin k) (Fin l) ℂ)
    (hc : ∀ (i : Fin k) (j : Fin l),
      a * X i j + (if h : i.val + 1 < k then X ⟨i.val + 1, h⟩ j else 0) =
      c * X i j + (if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0)) :
    X = 0 := by
  have hind : ∀ (s : ℕ) (i : Fin k) (j : Fin l), (k - 1 - i.val) + j.val = s → X i j = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j hs
      have hiLt := i.isLt
      have hjLt := j.isLt
      have h1 : (if h : i.val + 1 < k then X ⟨i.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · exact ih ((k - 1 - (i.val + 1)) + j.val) (by omega) ⟨i.val + 1, h⟩ j rfl
        · rfl
      have h2 : (if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · exact ih ((k - 1 - i.val) + (j.val - 1)) (by omega) i ⟨j.val - 1, by omega⟩ rfl
        · rfl
      have heq := hc i j
      rw [h1, h2, add_zero, add_zero] at heq
      have hdiff : (a - c) * X i j = 0 := by linear_combination heq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hac)
  ext i j
  exact hind _ i j rfl

def toeplitzBlock (k l : ℕ) (f : Fin (min k l) → ℂ) : Matrix (Fin k) (Fin l) ℂ :=
  fun i j =>
    if h : i.val + l ≤ j.val + min k l then f ⟨j.val + min k l - (i.val + l), by omega⟩ else 0

lemma jordanBlock_comm_eq_iff {k l : ℕ} {a : ℂ} (X : Matrix (Fin k) (Fin l) ℂ) :
    (∀ (i : Fin k) (j : Fin l),
      a * X i j + (if h : i.val + 1 < k then X ⟨i.val + 1, h⟩ j else 0) =
      a * X i j + (if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0)) ↔
    ∃ f : Fin (min k l) → ℂ, X = toeplitzBlock k l f := by
  constructor
  · intro hc
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨Fin.elim0 ∘ Fin.cast (min_eq_left (Nat.zero_le l)), by ext i; exact i.elim0⟩
    by_cases hl0 : l = 0
    · subst hl0; exact ⟨Fin.elim0 ∘ Fin.cast (min_eq_right (Nat.zero_le k)), by ext _ j; exact j.elim0⟩
    have hstep : ∀ (i : Fin k) (j : Fin l),
        (if h : i.val + 1 < k then X ⟨i.val + 1, h⟩ j else 0) =
        (if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0) :=
      fun i j => add_left_cancel (hc i j)
    have hzero : ∀ (i : Fin k) (j : Fin l), ¬ (i.val + l ≤ j.val + min k l) → X i j = 0 := by
      intro i j hnot
      by_cases hkl : k ≤ l
      · have hm : min k l = k := min_eq_left hkl
        have hind : ∀ (t : ℕ) (i : Fin k) (j : Fin l), k - 1 - i.val = t → j.val + k < i.val + l → X i j = 0 := by
          intro t; induction t with
          | zero =>
            intro i j hi hlt
            have hiLt := i.isLt
            have hjLt := j.isLt
            have hs := hstep i ⟨j.val + 1, by omega⟩
            simp only [show ¬ i.val + 1 < k by omega, show 0 < j.val + 1 by omega, ↓reduceDIte,
              Nat.add_sub_cancel] at hs
            exact hs.symm
          | succ t ih =>
            intro i j hi hlt
            have hiLt := i.isLt
            have hjLt := j.isLt
            have hs := hstep i ⟨j.val + 1, by omega⟩
            simp only [show i.val + 1 < k by omega, show 0 < j.val + 1 by omega, ↓reduceDIte,
              Nat.add_sub_cancel] at hs
            rw [← hs]
            exact ih ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact hind (k - 1 - i.val) i j rfl (by omega)
      · have hm : min k l = l := min_eq_right (le_of_not_ge hkl)
        have hind : ∀ (t : ℕ) (i : Fin k) (j : Fin l), j.val = t → j.val < i.val → X i j = 0 := by
          intro t; induction t with
          | zero =>
            intro i j hj hlt
            have hiLt := i.isLt
            have hs := hstep ⟨i.val - 1, by omega⟩ j
            simp only [show (i.val - 1) + 1 < k by omega, show ¬ 0 < j.val by omega, ↓reduceDIte] at hs
            have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
            rw [hi_eq] at hs
            exact hs
          | succ t ih =>
            intro i j hj hlt
            have hiLt := i.isLt
            have hs := hstep ⟨i.val - 1, by omega⟩ j
            simp only [show (i.val - 1) + 1 < k by omega, show 0 < j.val by omega, ↓reduceDIte] at hs
            have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
            rw [hi_eq] at hs
            rw [hs]
            exact ih ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact hind j.val i j rfl (by omega)
    let f : Fin (min k l) → ℂ := fun t => X ⟨0, by omega⟩ ⟨l - min k l + t.val, by have := t.isLt; omega⟩
    have hdiag : ∀ (i : Fin k) (j : Fin l) (h : i.val + l ≤ j.val + min k l),
        X i j = f ⟨j.val + min k l - (i.val + l), by have := j.isLt; omega⟩ := by
      have hind : ∀ (n : ℕ) (hn : n < k) (j : Fin l) (h : n + l ≤ j.val + min k l),
          X ⟨n, hn⟩ j = f ⟨j.val + min k l - (n + l), by have := j.isLt; omega⟩ := by
        intro n
        induction n with
        | zero =>
          intro hn j h
          dsimp only [f]
          congr 1; exact Fin.ext (by dsimp; omega)
        | succ n ih =>
          intro hn j h
          have hlt : 0 < j.val := by omega
          have hs := hstep ⟨n, by omega⟩ j
          simp only [show n + 1 < k by omega, hlt, ↓reduceDIte] at hs
          rw [hs, ih (by omega) ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
      intro i j h
      exact hind i.val i.isLt j h
    refine ⟨f, ?_⟩
    ext i j
    by_cases h : i.val + l ≤ j.val + min k l
    · rw [toeplitzBlock, dif_pos h, hdiag i j h]
    · rw [toeplitzBlock, dif_neg h, hzero i j h]
  · rintro ⟨f, rfl⟩ i j
    congr 1
    dsimp only [toeplitzBlock]
    by_cases h1 : i.val + 1 < k
    · rw [dif_pos h1]
      by_cases h2 : 0 < j.val
      · rw [dif_pos h2]
        by_cases hc1 : i.val + 1 + l ≤ j.val + min k l
        · rw [dif_pos hc1, dif_pos (by omega : i.val + l ≤ (j.val - 1) + min k l)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg hc1, dif_neg (by omega : ¬ i.val + l ≤ (j.val - 1) + min k l)]
      · rw [dif_neg h2, dif_neg (by omega : ¬ i.val + 1 + l ≤ j.val + min k l)]
    · rw [dif_neg h1]
      by_cases h2 : 0 < j.val
      · rw [dif_pos h2, dif_neg (by omega : ¬ i.val + l ≤ (j.val - 1) + min k l)]
      · rw [dif_neg h2]

lemma jordanMat_mul_apply {b : ℕ} (α : Fin b → ℂ) (sz : Fin b → ℕ)
    (X : Matrix (jordanIdx sz) (jordanIdx sz) ℂ) (x y : jordanIdx sz) :
    (jordanMat α sz * X) x y =
      α x.1 * X x y +
      (if h : x.2.val + 1 < sz x.1 then X ⟨x.1, ⟨x.2.val + 1, h⟩⟩ y else 0) := by
  simp only [Matrix.mul_apply, jordanMat]
  have hsum : ∑ z : jordanIdx sz,
      (if x.1 = z.1 then if x.2.val = z.2.val then α x.1 else if x.2.val + 1 = z.2.val then 1 else 0 else 0) * X z y =
      ∑ r : Fin (sz x.1), (if x.2.val = r.val then α x.1 else if x.2.val + 1 = r.val then 1 else 0) * X ⟨x.1, r⟩ y := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single x.1]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x.2)]
  simp only [↓reduceIte]
  congr 1
  by_cases h : x.2.val + 1 < sz x.1
  · rw [dif_pos h]
    let x' : Fin (sz x.1) := ⟨x.2.val + 1, h⟩
    have hx'_mem : x' ∈ Finset.univ.erase x.2 :=
      Finset.mem_erase.mpr ⟨fun he => by have := congr_arg Fin.val he; dsimp [x'] at this; omega, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single x']
    · simp [x']
    · intro r hr hne
      have hr1 : r ≠ x.2 := (Finset.mem_erase.mp hr).1
      have h1 : x.2.val ≠ r.val := fun he => hr1 (Fin.ext he.symm)
      have h2 : x.2.val + 1 ≠ r.val := fun he => hne (Fin.ext he.symm)
      simp [h1, h2]
    · intro h'; exact (h' hx'_mem).elim
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ≠ x.2 := (Finset.mem_erase.mp hr).1
    have h1 : x.2.val ≠ r.val := fun he => hr1 (Fin.ext he.symm)
    have h2 : x.2.val + 1 ≠ r.val := by have := r.isLt; omega
    simp [h1, h2]

lemma mul_jordanMat_apply {b : ℕ} (α : Fin b → ℂ) (sz : Fin b → ℕ)
    (X : Matrix (jordanIdx sz) (jordanIdx sz) ℂ) (x y : jordanIdx sz) :
    (X * jordanMat α sz) x y =
      α y.1 * X x y +
      (if h : 0 < y.2.val then X x ⟨y.1, ⟨y.2.val - 1, by omega⟩⟩ else 0) := by
  simp only [Matrix.mul_apply, jordanMat]
  have hsum : ∑ z : jordanIdx sz,
      X x z * (if z.1 = y.1 then if z.2.val = y.2.val then α z.1 else if z.2.val + 1 = y.2.val then 1 else 0 else 0) =
      ∑ r : Fin (sz y.1), X x ⟨y.1, r⟩ * (if r.val = y.2.val then α y.1 else if r.val + 1 = y.2.val then 1 else 0) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single y.1]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y.2)]
  simp only [↓reduceIte, mul_comm (X x y) (α y.1)]
  congr 1
  by_cases h : 0 < y.2.val
  · rw [dif_pos h]
    let y' : Fin (sz y.1) := ⟨y.2.val - 1, by omega⟩
    have hy'_mem : y' ∈ Finset.univ.erase y.2 :=
      Finset.mem_erase.mpr ⟨fun he => by have := congr_arg Fin.val he; dsimp [y'] at this; omega, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single y']
    · simp [y', Nat.sub_add_cancel h, show y.2.val - 1 ≠ y.2.val by omega]
    · intro r hr hne
      have hr1 : r ≠ y.2 := (Finset.mem_erase.mp hr).1
      have h1 : r.val ≠ y.2.val := fun he => hr1 (Fin.ext he)
      have h2 : r.val + 1 ≠ y.2.val := fun he => hne (Fin.ext (by dsimp [y']; omega))
      simp [h1, h2]
    · intro h'; exact (h' hy'_mem).elim
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ≠ y.2 := (Finset.mem_erase.mp hr).1
    have h1 : r.val ≠ y.2.val := fun he => hr1 (Fin.ext he)
    have h2 : r.val + 1 ≠ y.2.val := by omega
    simp [h1, h2]

lemma part3_jordan {b : ℕ} (α : Fin b → ℂ) (sz : Fin b → ℕ) :
    Module.finrank ℂ (jordanCentSubmodule α sz) =
      ∑ a : Fin b, ∑ c : Fin b, if α a = α c then min (sz a) (sz c) else 0 := by
  let Idx := Σ p : {p : Fin b × Fin b // α p.1 = α p.2}, Fin (min (sz p.1.1) (sz p.1.2))
  let φ : (Idx → ℂ) →ₗ[ℂ] jordanCentSubmodule α sz :=
    { toFun := fun f =>
        ⟨Matrix.of fun x y =>
          if h : α x.1 = α y.1 then
            if h2 : x.2.val + sz y.1 ≤ y.2.val + min (sz x.1) (sz y.1) then
              f ⟨⟨(x.1, y.1), h⟩, ⟨y.2.val + min (sz x.1) (sz y.1) - (x.2.val + sz y.1),
                by dsimp only; have := x.2.isLt; have := y.2.isLt; omega⟩⟩
            else 0
          else 0, by
          change _ * jordanMat α sz = jordanMat α sz * _
          ext x y
          rw [mul_jordanMat_apply, jordanMat_mul_apply]
          by_cases h : α x.1 = α y.1
          · simp only [Matrix.of_apply, h, ↓reduceDIte]
            let blk : Matrix (Fin (sz x.1)) (Fin (sz y.1)) ℂ :=
              toeplitzBlock (sz x.1) (sz y.1) fun t => f ⟨⟨(x.1, y.1), h⟩, t⟩
            have hiff := (jordanBlock_comm_eq_iff (a := α x.1) blk).mpr ⟨_, rfl⟩ x.2 y.2
            exact congr_arg _ (add_left_cancel hiff.symm)
          · simp [Matrix.of_apply, h]⟩
      map_add' := fun f g => by
        ext x y
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
        by_cases h : α x.1 = α y.1
        · by_cases h2 : x.2.val + sz y.1 ≤ y.2.val + min (sz x.1) (sz y.1) <;> simp [h, h2]
        · simp [h]
      map_smul' := fun r f => by
        ext x y
        simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply]
        by_cases h : α x.1 = α y.1
        · by_cases h2 : x.2.val + sz y.1 ≤ y.2.val + min (sz x.1) (sz y.1) <;> simp [h, h2]
        · simp [h] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro f g hfg
      ext ⟨⟨⟨a, c⟩, h⟩, t⟩
      have ht : t.val < min (sz a) (sz c) := t.isLt
      let i0 : Fin (sz a) := ⟨0, by have := min_le_left (sz a) (sz c); omega⟩
      let j0 : Fin (sz c) := ⟨sz c - min (sz a) (sz c) + t.val, by have := min_le_right (sz a) (sz c); omega⟩
      have heq := congr_fun (congr_fun (congr_arg Subtype.val hfg) ⟨a, i0⟩) ⟨c, j0⟩
      have h2 : i0.val + sz c ≤ j0.val + min (sz a) (sz c) := by dsimp [i0, j0]; have := min_le_right (sz a) (sz c); omega
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, h, h2, ↓reduceDIte] at heq
      have hteq : (⟨j0.val + min (sz a) (sz c) - (i0.val + sz c),
          by have := i0.isLt; have := j0.isLt; have := min_le_right (sz a) (sz c); omega⟩ : Fin (min (sz a) (sz c))) = t :=
        Fin.ext (by dsimp [i0, j0]; have := min_le_right (sz a) (sz c); omega)
      rwa [hteq] at heq
    · rintro ⟨X, hX⟩
      have hcomm : ∀ x y, α x.1 * X x y + (if h : x.2.val + 1 < sz x.1 then X ⟨x.1, ⟨x.2.val + 1, h⟩⟩ y else 0) =
          α y.1 * X x y + (if h : 0 < y.2.val then X x ⟨y.1, ⟨y.2.val - 1, by omega⟩⟩ else 0) := by
        intro x y
        have := congr_fun (congr_fun hX.symm x) y
        rwa [jordanMat_mul_apply, mul_jordanMat_apply] at this
      have hblk_eq : ∀ a c : Fin b, α a = α c →
          ∃ g : Fin (min (sz a) (sz c)) → ℂ,
            (fun i j => X ⟨a, i⟩ ⟨c, j⟩) = toeplitzBlock (sz a) (sz c) g := fun a c h =>
        (jordanBlock_comm_eq_iff (a := α a) (fun i j => X ⟨a, i⟩ ⟨c, j⟩)).mp fun i j => by
          simpa [h] using hcomm ⟨a, i⟩ ⟨c, j⟩
      let getG (a c : Fin b) (h : α a = α c) : Fin (min (sz a) (sz c)) → ℂ := (hblk_eq a c h).choose
      have hgetG : ∀ a c h, (fun i j => X ⟨a, i⟩ ⟨c, j⟩) = toeplitzBlock (sz a) (sz c) (getG a c h) :=
        fun a c h => (hblk_eq a c h).choose_spec
      refine ⟨fun ⟨⟨⟨a, c⟩, h⟩, t⟩ => getG a c h t, ?_⟩
      ext x y
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      by_cases h : α x.1 = α y.1
      · simp only [h, ↓reduceDIte]
        have hx := congr_fun (congr_fun (hgetG x.1 y.1 h) x.2) y.2
        rw [hx]; dsimp only [toeplitzBlock]
      · simp only [h, ↓reduceDIte]
        have hzero := jordanBlock_comm_ne h (fun i j => X ⟨x.1, i⟩ ⟨y.1, j⟩) fun i j => hcomm ⟨x.1, i⟩ ⟨y.1, j⟩
        exact (congr_fun (congr_fun hzero x.2) y.2).symm
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  calc ∑ p : {p : Fin b × Fin b // α p.1 = α p.2}, min (sz p.1.1) (sz p.1.2)
      = ∑ p : Fin b × Fin b, if α p.1 = α p.2 then min (sz p.1) (sz p.2) else 0 := by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin b × Fin b => α p.1 = α p.2)
            (fun p => by simp) (fun p : Fin b × Fin b => min (sz p.1) (sz p.2))).symm
    _ = ∑ a : Fin b, ∑ c : Fin b, if α a = α c then min (sz a) (sz c) else 0 := Fintype.sum_prod_type _

lemma part3_sim {q : ℕ} (Q Q' T : Matrix (Fin q) (Fin q) ℂ) (hT : IsUnit T.det)
    (hQ : Q = T * Q' * T⁻¹) :
    Module.finrank ℂ (centSubmodule Q) = Module.finrank ℂ (centSubmodule Q') := by
  let e : centSubmodule Q' ≃ₗ[ℂ] centSubmodule Q :=
    { toFun := fun g => ⟨T * g.1 * T⁻¹, by
        change (T * g.1 * T⁻¹) * Q = Q * (T * g.1 * T⁻¹)
        rw [hQ]
        calc (T * g.1 * T⁻¹) * (T * Q' * T⁻¹) = T * (g.1 * Q') * T⁻¹ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
          _ = T * (Q' * g.1) * T⁻¹ := by rw [g.2]
          _ = (T * Q' * T⁻¹) * (T * g.1 * T⁻¹) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]⟩
      invFun := fun g => ⟨T⁻¹ * g.1 * T, by
        change (T⁻¹ * g.1 * T) * Q' = Q' * (T⁻¹ * g.1 * T)
        have hQ' : Q' = T⁻¹ * Q * T := by
          rw [hQ]; simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
        rw [hQ']
        calc (T⁻¹ * g.1 * T) * (T⁻¹ * Q * T) = T⁻¹ * (g.1 * Q) * T := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
          _ = T⁻¹ * (Q * g.1) * T := by rw [g.2]
          _ = (T⁻¹ * Q * T) * (T⁻¹ * g.1 * T) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]⟩
      map_add' := fun a b => by
        ext i j; simp [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext i j; simp
      left_inv := fun g => Subtype.ext (by
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hT, Matrix.one_mul])
      right_inv := fun g => Subtype.ext (by
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]) }
  exact e.finrank_eq.symm

lemma diag_cent_finrank {q : ℕ} (μ : Fin q → ℂ) :
    Module.finrank ℂ (centSubmodule (Matrix.diagonal μ)) =
      ∑ i : Fin q, ∑ j : Fin q, if μ i = μ j then 1 else 0 := by
  let S := {p : Fin q × Fin q // μ p.1 = μ p.2}
  let φ : (S → ℂ) ≃ₗ[ℂ] centSubmodule (Matrix.diagonal μ) :=
    { toFun := fun f => ⟨Matrix.of fun i j => if h : μ i = μ j then f ⟨(i, j), h⟩ else 0, by
        change _ * Matrix.diagonal μ = Matrix.diagonal μ * _
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
        by_cases h : μ i = μ j <;> simp [h, mul_comm]⟩
      invFun := fun g p => g.1 p.1.1 p.1.2
      map_add' := fun f g => by
        ext i j
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
        by_cases h : μ i = μ j <;> simp [h]
      map_smul' := fun r f => by
        ext i j
        simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply]
        by_cases h : μ i = μ j <;> simp [h]
      left_inv := fun f => by ext ⟨⟨i, j⟩, h⟩; simp [Matrix.of_apply, h]
      right_inv := fun g => Subtype.ext (by
        ext i j
        simp only [Matrix.of_apply]
        have hc := congr_fun (congr_fun g.2 i) j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
        by_cases h : μ i = μ j
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have : (μ i - μ j) * g.1 i j = 0 := by linear_combination -hc
          exact ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)).symm) }
  rw [← φ.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  calc (Finset.univ.filter fun p : Fin q × Fin q => μ p.1 = μ p.2).card
      = ∑ p : Fin q × Fin q, if μ p.1 = μ p.2 then 1 else 0 := by simp [Finset.sum_boole]
    _ = ∑ i : Fin q, ∑ j : Fin q, if μ i = μ j then 1 else 0 := Fintype.sum_prod_type _

noncomputable def centUnits_sim_homeo {q : ℕ} (Q Q' T : Matrix (Fin q) (Fin q) ℂ) (hT : IsUnit T.det)
    (hQ : Q = T * Q' * T⁻¹) : centUnits Q ≃ₜ centUnits Q' where
  toFun g := ⟨T⁻¹ * g.1 * T, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
      have hre : Ring.inverse T.det * g.1.det * T.det = g.1.det := by
        rw [mul_comm (Ring.inverse T.det) g.1.det, mul_assoc, Ring.inverse_mul_cancel T.det hT, mul_one]
      rw [hre]; exact g.2.1
    · have hQ' : Q' = T⁻¹ * Q * T := by
        rw [hQ]; simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
      rw [hQ']
      calc (T⁻¹ * g.1 * T) * (T⁻¹ * Q * T) = T⁻¹ * (g.1 * Q) * T := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
        _ = T⁻¹ * (Q * g.1) * T := by rw [g.2.2]
        _ = (T⁻¹ * Q * T) * (T⁻¹ * g.1 * T) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]⟩
  invFun g := ⟨T * g.1 * T⁻¹, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
      have hre : T.det * g.1.det * Ring.inverse T.det = g.1.det := by
        rw [mul_comm T.det g.1.det, mul_assoc, Ring.mul_inverse_cancel T.det hT, mul_one]
      rw [hre]; exact g.2.1
    · rw [hQ]
      calc (T * g.1 * T⁻¹) * (T * Q' * T⁻¹) = T * (g.1 * Q') * T⁻¹ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
        _ = T * (Q' * g.1) * T⁻¹ := by rw [g.2.2]
        _ = (T * Q' * T⁻¹) * (T * g.1 * T⁻¹) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]⟩
  left_inv g := Subtype.ext (by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hT, Matrix.one_mul])
  right_inv g := Subtype.ext (by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hT, Matrix.one_mul])
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const) _

lemma part4 {p q : ℕ} (hqp : q ≤ p) (μ : Fin q → ℂ)
    (P : Matrix (Fin p) (Fin p) ℂ) (Q T : Matrix (Fin q) (Fin q) ℂ)
    (S : Matrix (Fin p) (Fin p) ℂ)
    (hμ_inj : Function.Injective μ) (hμ_ne : ∀ i : Fin q, μ i ≠ 0)
    (hT : IsUnit T.det) (hQ : Q = T * Matrix.diagonal μ * T⁻¹)
    (hS : IsUnit S.det) (hP : P = S * padZero hqp Q * S⁻¹) :
    (solVariety P Q).Nonempty ∧
    Nonempty (solVariety P Q ≃ₜ (Fin q → ℂˣ)) ∧
    Module.finrank ℂ (centSubmodule Q) = q := by
  have hQdet : IsUnit Q.det := by
    rw [hQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
        mul_comm T.det (Matrix.diagonal μ).det, mul_assoc, Ring.mul_inverse_cancel T.det hT, mul_one,
        Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hμ_ne i)
  have hne : (solVariety P Q).Nonempty := (part2 P Q hQdet).mpr ⟨hqp, S, hS, hP⟩
  obtain ⟨⟨A0, B0⟩, hAB0⟩ := hne
  obtain ⟨e1, _, _⟩ := (part1 P Q A0 B0 hQdet hAB0).2.2.1
  let e2 := centUnits_sim_homeo Q (Matrix.diagonal μ) T hT hQ
  have hdiag_mem : ∀ (g : centUnits (Matrix.diagonal μ)) (j k : Fin q), j ≠ k → g.1 j k = 0 :=
    fun g j k hjk => by
      have hc := congr_fun (congr_fun g.2.2 j) k
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      have : (μ j - μ k) * g.1 j k = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (fun he => hjk (hμ_inj he)))
  have hdiag_ne : ∀ (g : centUnits (Matrix.diagonal μ)) (i : Fin q), g.1 i i ≠ 0 := fun g i => by
    have hmeq : g.1 = Matrix.diagonal (fun j => g.1 j j) := by
      ext j k; by_cases h : j = k <;> simp [h, hdiag_mem g]
    have hu := g.2.1
    rw [hmeq, Matrix.det_diagonal, isUnit_iff_ne_zero] at hu
    exact Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ i)
  let e3 : centUnits (Matrix.diagonal μ) ≃ₜ (Fin q → ℂˣ) :=
    { toFun := fun g i => Units.mk0 (g.1 i i) (hdiag_ne g i)
      invFun := fun u => ⟨Matrix.diagonal fun i => (u i : ℂ), by
        refine ⟨?_, ?_⟩
        · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero
        · ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases h : i = j <;> simp [h, mul_comm]⟩
      left_inv := fun g => Subtype.ext (by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h, hdiag_mem g i j h])
      right_inv := fun u => by ext i; simp
      continuous_toFun := continuous_pi fun i =>
        Units.continuous_iff.mpr ⟨(continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val),
          Continuous.inv₀ ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))
            fun g => hdiag_ne g i⟩
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i => continuous_pi fun j => by
          by_cases h : i = j
          · subst h
            change Continuous fun u : Fin q → ℂˣ => (Matrix.diagonal fun k => (u k : ℂ)) i i
            simp_rw [Matrix.diagonal_apply_eq]
            exact Units.continuous_val.comp (continuous_apply i)
          · change Continuous fun u : Fin q → ℂˣ => (Matrix.diagonal fun k => (u k : ℂ)) i j
            simp_rw [Matrix.diagonal_apply_ne _ h]
            exact continuous_const)
        fun u => ⟨by
          rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero, by
          ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases h : i = j <;> simp [h, mul_comm]⟩ }
  have hdim : Module.finrank ℂ (centSubmodule Q) = q := by
    rw [part3_sim Q (Matrix.diagonal μ) T hT hQ, diag_cent_finrank]
    simp [hμ_inj.eq_iff]
  exact ⟨⟨(A0, B0), hAB0⟩, ⟨(e1.symm.trans e2).trans e3⟩, hdim⟩

lemma part5 (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) :
    let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![α, β, β, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![α, β, β]
    (solVariety P Q).Nonempty ∧
    Nonempty (solVariety P Q ≃ₜ centUnits Q) ∧
    Module.finrank ℂ (centSubmodule Q) = 5 := by
  intro P Q
  let A0 : Matrix (Fin 4) (Fin 3) ℂ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let B0 : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun i j => if i.val = j.val then Q i i else 0
  have hAB0 : (A0, B0) ∈ solVariety P Q := by
    constructor
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [P, Q, A0, B0]
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [Q, A0, B0]
  have hQdet : IsUnit Q.det := by
    rw [show Q = Matrix.diagonal ![α, β, β] from rfl, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [isUnit_iff_ne_zero, hα, hβ]
  obtain ⟨e, _, _⟩ := (part1 P Q A0 B0 hQdet hAB0).2.2.1
  have hdim : Module.finrank ℂ (centSubmodule Q) = 5 := by
    rw [show Q = Matrix.diagonal ![α, β, β] from rfl, diag_cent_finrank]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hαβ, hαβ.symm, ↓reduceIte]; norm_num
  exact ⟨⟨(A0, B0), hAB0⟩, ⟨e.symm⟩, hdim⟩

lemma pow_fromBlocks_diag {p1 p0 : ℕ} (P1 : Matrix (Fin p1) (Fin p1) ℂ) (P0 : Matrix (Fin p0) (Fin p0) ℂ) :
    ∀ k : ℕ, (Matrix.fromBlocks P1 0 0 P0) ^ k = Matrix.fromBlocks (P1 ^ k) 0 0 (P0 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_fromBlocks_diag P1 P0 k, Matrix.fromBlocks_multiply]
    simp [← pow_succ]

lemma part6_fitting {p1 q1 p0 q0 : ℕ}
    (P1 : Matrix (Fin p1) (Fin p1) ℂ) (Q1 : Matrix (Fin q1) (Fin q1) ℂ)
    (P0 : Matrix (Fin p0) (Fin p0) ℂ) (Q0 : Matrix (Fin q0) (Fin q0) ℂ)
    (hP1 : IsUnit P1.det) (hQ1 : IsUnit Q1.det)
    (hP0 : IsNilpotent P0) (hQ0 : IsNilpotent Q0) :
    ∃ f : (solVariety P1 Q1 × solVariety P0 Q0) ≃
      {AB : Matrix (Fin p1 ⊕ Fin p0) (Fin q1 ⊕ Fin q0) ℂ ×
            Matrix (Fin q1 ⊕ Fin q0) (Fin p1 ⊕ Fin p0) ℂ |
        Matrix.fromBlocks P1 0 0 P0 = AB.1 * AB.2 ∧
        Matrix.fromBlocks Q1 0 0 Q0 = AB.2 * AB.1},
      ∀ x, (f x).1 = (Matrix.fromBlocks x.1.1.1 0 0 x.2.1.1,
                      Matrix.fromBlocks x.1.1.2 0 0 x.2.1.2) := by
  obtain ⟨k1, hk1⟩ := hP0
  obtain ⟨k2, hk2⟩ := hQ0
  let k := max k1 k2
  have hP0k : P0 ^ k = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_left k1 k2)
    change P0 ^ (max k1 k2) = 0; rw [hr, pow_add, hk1, Matrix.zero_mul]
  have hQ0k : Q0 ^ k = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_right k1 k2)
    change Q0 ^ (max k1 k2) = 0; rw [hr, pow_add, hk2, Matrix.zero_mul]
  have hP1k : IsUnit (P1 ^ k).det := by rw [Matrix.det_pow]; exact hP1.pow k
  have hQ1k : IsUnit (Q1 ^ k).det := by rw [Matrix.det_pow]; exact hQ1.pow k
  have hkill : ∀ (A : Matrix (Fin p1 ⊕ Fin p0) (Fin q1 ⊕ Fin q0) ℂ)
      (B : Matrix (Fin q1 ⊕ Fin q0) (Fin p1 ⊕ Fin p0) ℂ),
      Matrix.fromBlocks P1 0 0 P0 = A * B →
      Matrix.fromBlocks Q1 0 0 Q0 = B * A →
      A.toBlocks₁₂ = 0 ∧ A.toBlocks₂₁ = 0 ∧ B.toBlocks₁₂ = 0 ∧ B.toBlocks₂₁ = 0 := by
    intro A B hP hQ
    have hPA : Matrix.fromBlocks P1 0 0 P0 * A = A * Matrix.fromBlocks Q1 0 0 Q0 := by
      rw [hP, hQ, Matrix.mul_assoc]
    have hQB : Matrix.fromBlocks Q1 0 0 Q0 * B = B * Matrix.fromBlocks P1 0 0 P0 := by
      rw [hQ, hP, Matrix.mul_assoc]
    have hPAk : ∀ n : ℕ, (Matrix.fromBlocks P1 0 0 P0) ^ n * A = A * (Matrix.fromBlocks Q1 0 0 Q0) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.mul_assoc, hPA, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
    have hQBk : ∀ n : ℕ, (Matrix.fromBlocks Q1 0 0 Q0) ^ n * B = B * (Matrix.fromBlocks P1 0 0 P0) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.mul_assoc, hQB, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
    have hkA := hPAk k; have hkB := hQBk k
    rw [pow_fromBlocks_diag, pow_fromBlocks_diag, hP0k, hQ0k] at hkA hkB
    rw [← Matrix.fromBlocks_toBlocks A] at hkA
    rw [← Matrix.fromBlocks_toBlocks B] at hkB
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hkA hkB
    have hA12 : P1 ^ k * A.toBlocks₁₂ = 0 := by
      ext i j; simpa using congr_fun (congr_fun hkA (Sum.inl i)) (Sum.inr j)
    have hA21 : 0 = A.toBlocks₂₁ * Q1 ^ k := by
      ext i j; simpa using congr_fun (congr_fun hkA (Sum.inr i)) (Sum.inl j)
    have hB12 : Q1 ^ k * B.toBlocks₁₂ = 0 := by
      ext i j; simpa using congr_fun (congr_fun hkB (Sum.inl i)) (Sum.inr j)
    have hB21 : 0 = B.toBlocks₂₁ * P1 ^ k := by
      ext i j; simpa using congr_fun (congr_fun hkB (Sum.inr i)) (Sum.inl j)
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A.toBlocks₁₂ = (P1 ^ k)⁻¹ * (P1 ^ k * A.toBlocks₁₂) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP1k, Matrix.one_mul]
        _ = 0 := by rw [hA12, Matrix.mul_zero]
    · calc A.toBlocks₂₁ = (A.toBlocks₂₁ * Q1 ^ k) * (Q1 ^ k)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ1k, Matrix.mul_one]
        _ = 0 := by rw [← hA21, Matrix.zero_mul]
    · calc B.toBlocks₁₂ = (Q1 ^ k)⁻¹ * (Q1 ^ k * B.toBlocks₁₂) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ1k, Matrix.one_mul]
        _ = 0 := by rw [hB12, Matrix.mul_zero]
    · calc B.toBlocks₂₁ = (B.toBlocks₂₁ * P1 ^ k) * (P1 ^ k)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP1k, Matrix.mul_one]
        _ = 0 := by rw [← hB21, Matrix.zero_mul]
  let f : (solVariety P1 Q1 × solVariety P0 Q0) ≃
      {AB : Matrix (Fin p1 ⊕ Fin p0) (Fin q1 ⊕ Fin q0) ℂ ×
            Matrix (Fin q1 ⊕ Fin q0) (Fin p1 ⊕ Fin p0) ℂ |
        Matrix.fromBlocks P1 0 0 P0 = AB.1 * AB.2 ∧
        Matrix.fromBlocks Q1 0 0 Q0 = AB.2 * AB.1} :=
    { toFun := fun ⟨ab1, ab0⟩ =>
        ⟨(Matrix.fromBlocks ab1.1.1 0 0 ab0.1.1, Matrix.fromBlocks ab1.1.2 0 0 ab0.1.2), by
          simp [Matrix.fromBlocks_multiply, ab1.2.1, ab0.2.1, ab1.2.2, ab0.2.2]⟩
      invFun := fun x =>
        let hk := hkill x.1.1 x.1.2 x.2.1 x.2.2
        (⟨(x.1.1.toBlocks₁₁, x.1.2.toBlocks₁₁), by
          have hP' := x.2.1; have hQ' := x.2.2
          rw [← Matrix.fromBlocks_toBlocks x.1.1, ← Matrix.fromBlocks_toBlocks x.1.2, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hP' hQ'
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hP' hQ'
          exact ⟨by ext i j; simpa using congr_fun (congr_fun hP' (Sum.inl i)) (Sum.inl j),
                 by ext i j; simpa using congr_fun (congr_fun hQ' (Sum.inl i)) (Sum.inl j)⟩⟩,
         ⟨(x.1.1.toBlocks₂₂, x.1.2.toBlocks₂₂), by
          have hP' := x.2.1; have hQ' := x.2.2
          rw [← Matrix.fromBlocks_toBlocks x.1.1, ← Matrix.fromBlocks_toBlocks x.1.2, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hP' hQ'
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hP' hQ'
          exact ⟨by ext i j; simpa using congr_fun (congr_fun hP' (Sum.inr i)) (Sum.inr j),
                 by ext i j; simpa using congr_fun (congr_fun hQ' (Sum.inr i)) (Sum.inr j)⟩⟩)
      left_inv := fun ⟨⟨⟨A1, B1⟩, _⟩, ⟨⟨A0, B0⟩, _⟩⟩ => by
        dsimp only
        refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_))
        · exact Matrix.toBlocks_fromBlocks₁₁ A1 0 0 A0
        · exact Matrix.toBlocks_fromBlocks₁₁ B1 0 0 B0
        · exact Matrix.toBlocks_fromBlocks₂₂ A1 0 0 A0
        · exact Matrix.toBlocks_fromBlocks₂₂ B1 0 0 B0
      right_inv := fun ⟨⟨A, B⟩, hP, hQ⟩ => by
        have hk := hkill A B hP hQ
        have hA : Matrix.fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ = A := by
          rw [← hk.1, ← hk.2.1, Matrix.fromBlocks_toBlocks A]
        have hB : Matrix.fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ = B := by
          rw [← hk.2.2.1, ← hk.2.2.2, Matrix.fromBlocks_toBlocks B]
        exact Subtype.ext (Prod.ext hA hB) }
  exact ⟨f, fun _ => rfl⟩

lemma part6_zero (m0 d : ℕ) :
    (∀ (A : Matrix (Fin (m0 + d)) (Fin m0) ℂ),
      let r := Module.finrank ℂ (LinearMap.range A.mulVecLin)
      Module.finrank ℂ (zeroFiber A) = (m0 + d - r) * (m0 - r) ∧
      r * (2 * m0 + d - r) + (m0 + d - r) * (m0 - r) = m0 * (m0 + d)) ∧
    (∃ (L1 L2 : Submodule ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ × Matrix (Fin m0) (Fin (m0 + d)) ℂ)),
      (∀ x ∈ L1, x ∈ solVariety 0 0) ∧ (∀ x ∈ L2, x ∈ solVariety 0 0) ∧
      Module.finrank ℂ L1 = m0 * (m0 + d) ∧ Module.finrank ℂ L2 = m0 * (m0 + d)) := by
  constructor
  · intro A
    let r := Module.finrank ℂ (LinearMap.range A.mulVecLin)
    have hr_le : r ≤ m0 := by
      have := LinearMap.finrank_range_le A.mulVecLin
      simpa [r] using this
    have hker_dim : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = m0 - r := by
      have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      simp at this; omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
    have hC_dim : Module.finrank ℂ C = m0 + d - r := by
      have := Submodule.finrank_add_eq_of_isCompl hC
      simp at this; omega
    let pC : (Fin (m0 + d) → ℂ) →ₗ[ℂ] C :=
      Submodule.projectionOnto C (LinearMap.range A.mulVecLin) hC.symm
    let pR : (Fin (m0 + d) → ℂ) →ₗ[ℂ] LinearMap.range A.mulVecLin :=
      Submodule.projectionOnto (LinearMap.range A.mulVecLin) C hC
    have hpC_left : ∀ c : C, pC c.1 = c := fun c =>
      Submodule.projectionOnto_apply_left hC.symm c
    have hpC_right : ∀ v : LinearMap.range A.mulVecLin, pC v.1 = 0 := fun v =>
      Submodule.projectionOnto_apply_right hC.symm v
    have hpR_left : ∀ v : LinearMap.range A.mulVecLin, pR v.1 = v := fun v =>
      Submodule.projectionOnto_apply_left hC v
    have hpR_right : ∀ c : C, pR c.1 = 0 := fun c =>
      Submodule.projectionOnto_apply_right hC c
    have hdecomp : ∀ x : Fin (m0 + d) → ℂ, x = (pC x).1 + (pR x).1 := fun x => by
      have hx : x ∈ LinearMap.range A.mulVecLin ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨v, hv, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      have hc1 : pC (v + c) = ⟨c, hc⟩ := by
        rw [map_add, hpC_right ⟨v, hv⟩, zero_add, hpC_left ⟨c, hc⟩]
      have hr1 : pR (v + c) = ⟨v, hv⟩ := by
        rw [map_add, hpR_left ⟨v, hv⟩, hpR_right ⟨c, hc⟩, add_zero]
      change v + c = (pC (v + c)).1 + (pR (v + c)).1; rw [hc1, hr1]; dsimp only; exact add_comm v c
    let φ : zeroFiber A ≃ₗ[ℂ] (C →ₗ[ℂ] LinearMap.ker A.mulVecLin) :=
      { toFun := fun B =>
          { toFun := fun c => ⟨B.1.mulVec c.1, by
              change A.mulVec (B.1.mulVec c.1) = 0
              rw [Matrix.mulVec_mulVec, B.2.1, Matrix.zero_mulVec]⟩
            map_add' := fun c1 c2 => Subtype.ext (show B.1.mulVec (c1.1 + c2.1) = B.1.mulVec c1.1 + B.1.mulVec c2.1 from Matrix.mulVec_add B.1 c1.1 c2.1)
            map_smul' := fun s c => Subtype.ext (Matrix.mulVec_smul B.1 s c.1) }
        invFun := fun L =>
          ⟨Matrix.of fun i j => (L (pC (Pi.single j 1))).1 i, by
            constructor
            · ext i j
              rw [Matrix.mul_apply, Matrix.zero_apply]
              have hv : A.mulVec (L (pC (Pi.single j 1))).1 = 0 := (L _).2
              simpa [Matrix.of_apply, Matrix.mulVec, dotProduct] using congr_fun hv i
            · ext i j
              rw [Matrix.mul_apply, Matrix.zero_apply]
              have hlin : ∑ k : Fin (m0 + d),
                  (L (pC (Pi.single k 1))).1 i * A k j =
                  (L (pC (∑ k : Fin (m0 + d), A k j • (Pi.single k 1 : Fin (m0 + d) → ℂ)))).1 i := by
                rw [map_sum, map_sum]
                simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, Submodule.coe_smul_of_tower,
                  Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_congr rfl fun k _ => mul_comm _ _
              have hmem : ∑ k : Fin (m0 + d), A k j • (Pi.single k 1 : Fin (m0 + d) → ℂ) ∈ LinearMap.range A.mulVecLin := by
                refine ⟨Pi.single j 1, ?_⟩
                ext r'; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              have hproj0 : pC (∑ k : Fin (m0 + d), A k j • (Pi.single k 1 : Fin (m0 + d) → ℂ)) = 0 :=
                hpC_right ⟨_, hmem⟩
              simp only [Matrix.of_apply]
              rw [hlin, hproj0, map_zero]; rfl⟩
        map_add' := fun B1 B2 => by ext c i; simp [Submodule.coe_add, Matrix.add_mulVec]
        map_smul' := fun s B => by ext c i; simp [Matrix.smul_mulVec]
        left_inv := fun B => Subtype.ext (by
          ext i j
          simp only [Matrix.of_apply]
          have hright0 : B.1.mulVec (pR (Pi.single j 1)).1 = 0 := by
            obtain ⟨x, hx⟩ := (pR (Pi.single j 1)).2
            rw [← hx]; change B.1.mulVec (A.mulVec x) = 0
            rw [Matrix.mulVec_mulVec, B.2.2, Matrix.zero_mulVec]
          have hmv : B.1.mulVec (Pi.single j 1) = B.1.mulVec (pC (Pi.single j 1)).1 := by
            conv_lhs => rw [hdecomp (Pi.single j 1)]
            rw [Matrix.mulVec_add, hright0, add_zero]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using (congr_fun hmv i).symm)
        right_inv := fun L => by
          ext ⟨c, hc⟩ i
          have hmv : ∑ j : Fin (m0 + d),
              (L (pC (Pi.single j 1))).1 i * c j =
              (L (pC (∑ j : Fin (m0 + d), c j • (Pi.single j 1 : Fin (m0 + d) → ℂ)))).1 i := by
            rw [map_sum, map_sum]
            simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, Submodule.coe_smul_of_tower,
              Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          have hc_sum : ∑ j : Fin (m0 + d), c j • (Pi.single j 1 : Fin (m0 + d) → ℂ) = c := by
            ext r'; simp [Pi.single_apply]
          change ∑ j : Fin (m0 + d), (L (pC (Pi.single j 1))).1 i * c j = (L ⟨c, hc⟩).1 i
          rw [hmv, hc_sum, hpC_left ⟨c, hc⟩] }
    refine ⟨by rw [φ.finrank_eq, Module.finrank_linearMap, hC_dim, hker_dim], ?_⟩
    have h1 : r ≤ m0 + d := by omega
    have h2 : r ≤ 2 * m0 + d := by omega
    change (r : ℕ) * (2 * m0 + d - r) + (m0 + d - r) * (m0 - r) = m0 * (m0 + d)
    have hsub1 : ((2 * m0 + d - r : ℕ) : ℤ) = 2 * m0 + d - r := by omega
    have hsub2 : ((m0 + d - r : ℕ) : ℤ) = m0 + d - r := by omega
    have hsub3 : ((m0 - r : ℕ) : ℤ) = m0 - r := by omega
    zify
    rw [hsub1, hsub2, hsub3]
    ring
  · let L1 : Submodule ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ × Matrix (Fin m0) (Fin (m0 + d)) ℂ) :=
      LinearMap.range (LinearMap.inl ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ) (Matrix (Fin m0) (Fin (m0 + d)) ℂ))
    let L2 : Submodule ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ × Matrix (Fin m0) (Fin (m0 + d)) ℂ) :=
      LinearMap.range (LinearMap.inr ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ) (Matrix (Fin m0) (Fin (m0 + d)) ℂ))
    refine ⟨L1, L2, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨A, rfl⟩; simp [solVariety]
    · rintro _ ⟨B, rfl⟩; simp [solVariety]
    · have hinj : Function.Injective (LinearMap.inl ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ) (Matrix (Fin m0) (Fin (m0 + d)) ℂ)) :=
        fun _ _ h => congr_arg Prod.fst h
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
          Module.finrank_self, mul_one, mul_comm]
    · have hinj : Function.Injective (LinearMap.inr ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ) (Matrix (Fin m0) (Fin (m0 + d)) ℂ)) :=
        fun _ _ h => congr_arg Prod.snd h
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
          Module.finrank_self, mul_one]

lemma main_proof : type_of% @OMA.S_mo_162066_c2.main :=
  ⟨fun _ _ P Q A0 B0 hQ hAB0 => part1 P Q A0 B0 hQ hAB0,
   fun _ _ P Q hQ => part2 P Q hQ,
   ⟨fun _ α sz => part3_jordan α sz, fun _ Q Q' T hT hQ => part3_sim Q Q' T hT hQ⟩,
   fun _ _ hqp μ P Q T S hμ_inj hμ_ne hT hQ hS hP => part4 hqp μ P Q T S hμ_inj hμ_ne hT hQ hS hP,
   fun α β hα hβ hαβ => part5 α β hα hβ hαβ,
   ⟨fun _ _ _ _ P1 Q1 P0 Q0 hP1 hQ1 hP0 hQ0 => part6_fitting P1 Q1 P0 Q0 hP1 hQ1 hP0 hQ0,
    fun m0 d => part6_zero m0 d⟩,
   fun _ _ P Q ⟨A, B, hP, hQ⟩ => by rw [hP, hQ, Matrix.trace_mul_comm]⟩

end OMA_mo_162066_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_162066_c2.main :=
  OMA_mo_162066_c2_aux.main_proof
