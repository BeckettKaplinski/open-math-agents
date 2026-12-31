import OMAReductions.R_mo_275675_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The complement of the zero set of a real polynomial has finitely many path components.
The proof is an induction on the number of variables. Away from the zero set of a
polynomial `g` in the first variables, the polynomial can be replaced by a squarefree one
with only simple roots and constant degree, and then every point can be moved inside the
complement along any path of the base.
-/

namespace OMA.P_mo_275675_R1_H1

open Set Topology Filter

/-- `S` has a finite set of points that meets every path component of `S`. -/
def FinRep {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ T : Set X, T.Finite ∧ ∀ x ∈ S, ∃ t ∈ T, JoinedIn S x t

section Algebra
open Polynomial

theorem clear_denoms {A : Type*} [CommRing A] [IsDomain A] (q : (FractionRing A)[X]) :
    ∃ c : A, c ≠ 0 ∧ ∃ Q : A[X],
      Q.map (algebraMap A (FractionRing A)) = C (algebraMap A (FractionRing A) c) * q := by
  obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
  refine ⟨b, nonZeroDivisors.ne_zero hbm, _, hb.trans ?_⟩
  ext i
  simp [Algebra.smul_def]

theorem alg {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (P : A[X]) (hP : P ≠ 0) :
    ∃ (F : A[X]) (g : A), g ≠ 0 ∧ ∀ φ : A →+* ℝ, φ g ≠ 0 →
      φ (F.coeff F.natDegree) ≠ 0 ∧
      (∀ y, (F.map φ).eval y = 0 → ((derivative F).map φ).eval y ≠ 0) ∧
      (∀ y, (P.map φ).eval y = 0 ↔ (F.map φ).eval y = 0) := by
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι : Function.Injective ι := IsFractionRing.injective A K
  have hmap : Function.Injective (Polynomial.map ι) := Polynomial.map_injective ι hι
  have : CharZero K := charZero_of_injective_algebraMap hι
  have hp : P.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hP
  obtain ⟨r, n, hr, ⟨q, hq⟩, ⟨q', hq'⟩⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  have hsep : r.Separable := PerfectField.separable_iff_squarefree.mpr hr
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b, hb, F, hF⟩ := clear_denoms r
  obtain ⟨c₁, h₁, Q, hQ⟩ := clear_denoms q
  obtain ⟨c₂, h₂, Q', hQ'⟩ := clear_denoms q'
  obtain ⟨c₃, h₃, U, hU⟩ := clear_denoms u
  obtain ⟨c₄, h₄, V, hV⟩ := clear_denoms v
  change F.map ι = C (ι b) * r at hF
  change Q.map ι = C (ι c₁) * q at hQ
  change Q'.map ι = C (ι c₂) * q' at hQ'
  change U.map ι = C (ι c₃) * u at hU
  change V.map ι = C (ι c₄) * v at hV
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hF
    have h := hF.symm
    rw [mul_eq_zero, C_eq_zero, map_eq_zero_iff ι hι] at h
    exact h.elim hb hr.ne_zero
  have hF' : (derivative F).map ι = C (ι b) * derivative r := by
    rw [← derivative_map, hF, derivative_C_mul]
  have e₁ : F * Q = C (b * c₁) * P := by
    apply hmap
    simp only [Polynomial.map_mul, map_C, hF, hQ, hq, map_mul]
    ring
  have e₂ : C (b ^ n) * (P * Q') = C c₂ * F ^ n := by
    apply hmap
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, hF, hQ', map_pow, mul_pow]
    rw [hq']
    ring
  have e₃ : C c₄ * (U * F) + C c₃ * (V * derivative F) = C (c₃ * c₄ * b) := by
    apply hmap
    simp only [Polynomial.map_mul, Polynomial.map_add, map_C, hF, hF', hU, hV, map_mul]
    linear_combination (C (ι c₃) * C (ι c₄) * C (ι b)) * huv
  refine ⟨F, b * c₁ * c₂ * c₃ * c₄ * F.coeff F.natDegree, ?_, ?_⟩
  · have : F.coeff F.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hF0
    simp [hb, h₁, h₂, h₃, h₄, hF0]
  intro φ hφ
  simp only [map_mul, mul_ne_zero_iff] at hφ
  obtain ⟨⟨⟨⟨⟨kb, k₁⟩, k₂⟩, k₃⟩, k₄⟩, kl⟩ := hφ
  have ev (G H : A[X]) (h : G = H) (y : ℝ) : (G.map φ).eval y = (H.map φ).eval y := by rw [h]
  refine ⟨kl, fun y hy hy' => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have h := ev _ _ e₃ y
    simp only [Polynomial.map_mul, Polynomial.map_add, map_C, eval_mul, eval_add, eval_C,
      hy, hy', mul_zero, add_zero, map_mul] at h
    exact mul_ne_zero (mul_ne_zero k₃ k₄) kb h.symm
  · have h := ev _ _ e₂ y
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, eval_mul, eval_pow, eval_C,
      hy, zero_mul, mul_zero] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h.symm).resolve_left k₂)
  · have h := ev _ _ e₁ y
    simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, hy, zero_mul, map_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero kb k₁)

/-- The complement of the roots of a real polynomial in one variable. -/
theorem finRep_line (p : ℝ[X]) : FinRep {y : ℝ | p.eval y ≠ 0} := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, finite_empty, fun x hx => absurd (by simp [hp]) hx⟩
  let κ : ℝ → Finset ℝ := fun y => p.roots.toFinset.filter (· < y)
  let S : Set ℝ := {y | p.eval y ≠ 0}
  have hfin : (κ '' S).Finite :=
    (p.roots.toFinset.powerset.finite_toSet).subset (by
      rintro _ ⟨y, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr
        (Finset.filter_subset (fun z : ℝ => z < y) p.roots.toFinset)))
  have key : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → κ a = κ b → JoinedIn S a b := by
    intro a ha b hb hab h
    apply JoinedIn.of_segment_subset
    rw [segment_eq_Icc hab]
    intro z hz hz0
    have hza : a < z := lt_of_le_of_ne hz.1 (fun e => ha (e ▸ hz0))
    have hzb : z < b := lt_of_le_of_ne hz.2 (fun e => hb (e ▸ hz0))
    have hm : z ∈ κ b := by
      simp only [κ, Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨(mem_roots hp).mpr hz0, hzb⟩
    rw [← h] at hm
    simp only [κ, Finset.mem_filter] at hm
    exact absurd hm.2 (not_lt.mpr hza.le)
  obtain ⟨T, hTS, hT⟩ := (Set.exists_subset_bijOn S κ)
  refine ⟨T, Set.Finite.of_finite_image (hT.image_eq ▸ hfin) hT.injOn, fun x hx => ?_⟩
  have hx' : κ x ∈ κ '' T := by rw [hT.image_eq]; exact mem_image_of_mem _ hx
  obtain ⟨t, ht, hxt⟩ := hx'
  refine ⟨t, ht, ?_⟩
  rcases le_total x t with h | h
  · exact key x hx t (hTS ht) h hxt.symm
  · exact (key t (hTS ht) x hx h hxt).symm

end Algebra

section Local

variable {m : ℕ}

abbrev Base (m : ℕ) := Fin m → ℝ

noncomputable def ev (F : Polynomial (MvPolynomial (Fin m) ℝ)) (x : Base m) (y : ℝ) : ℝ :=
  (F.map (MvPolynomial.eval x)).eval y

theorem continuous_ev (F : Polynomial (MvPolynomial (Fin m) ℝ)) :
    Continuous (fun z : Base m × ℝ => ev F z.1 z.2) := by
  have h : (fun z : Base m × ℝ => ev F z.1 z.2) = fun z =>
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval z.1 (F.coeff i) * z.2 ^ i := by
    funext z
    rw [ev, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((MvPolynomial.continuous_eval (F.coeff i)).comp continuous_fst).mul
    (continuous_snd.pow i)

theorem hseg {W : Set (Base m × ℝ)} {x x' : Base m} {y : ℝ}
    (h : ∀ u ∈ segment ℝ x' x, (u, y) ∈ W) : JoinedIn W (x', y) (x, y) := by
  have h₁ : JoinedIn (segment ℝ x' x) x' x := JoinedIn.of_segment_subset subset_rfl
  have h₂ := h₁.map (f := fun u : Base m => (u, y)) (by fun_prop)
  exact h₂.mono (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem vjoin {W : Set (Base m × ℝ)} {x : Base m} {S : Set ℝ} {y y' : ℝ}
    (hS : JoinedIn S y y') (h : ∀ u ∈ S, (x, u) ∈ W) : JoinedIn W (x, y) (x, y') := by
  have h₂ := hS.map (f := fun u : ℝ => (x, u)) (by fun_prop)
  exact h₂.mono (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem segment_ball {x x' : Base m} {ε : ℝ} (h : x' ∈ Metric.ball x ε) :
    segment ℝ x' x ⊆ Metric.ball x ε :=
  (convex_ball x ε).segment_subset h (Metric.mem_ball_self (dist_nonneg.trans_lt h))

/-- For a nonzero leading coefficient the roots stay bounded near `x`. -/
theorem bounded_roots (F : Polynomial (MvPolynomial (Fin m) ℝ)) (x : Base m)
    (hl : MvPolynomial.eval x (F.coeff F.natDegree) ≠ 0) :
    ∃ R > 0, ∃ ε > 0, ∀ x' ∈ Metric.ball x ε, ∀ y : ℝ, R ≤ |y| → ev F x' y ≠ 0 := by
  let H := Polynomial.reflect F.natDegree F
  have h0 : ev H x 0 ≠ 0 := by
    rw [ev, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_reflect]
    simpa [Polynomial.revAt_le (Nat.zero_le _)] using hl
  have hopen : IsOpen {z : Base m × ℝ | ev H z.1 z.2 ≠ 0} :=
    isOpen_ne_fun (continuous_ev H) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x, 0) h0
  refine ⟨1 / ε + 1, by positivity, ε, hε, fun x' hx' y hy hy0 => ?_⟩
  have hypos : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  have hyne : y ≠ 0 := abs_pos.mp hypos
  have hinv : |y⁻¹| < ε := by
    rw [abs_inv]
    apply inv_lt_of_inv_lt₀ hε
    rw [← one_div]
    linarith
  have hmem : (x', y⁻¹) ∈ Metric.ball (x, (0 : ℝ)) ε := by
    rw [← ball_prod_same]
    exact ⟨hx', by simpa [Metric.mem_ball, Real.dist_eq] using hinv⟩
  have hne := hb hmem
  apply hne
  let _ := invertibleOfNonzero hyne
  have h := Polynomial.eval₂_reflect_mul_pow (MvPolynomial.eval x') y F.natDegree F le_rfl
  rw [invOf_eq_inv, ← Polynomial.eval_map, ← Polynomial.eval_map] at h
  change ev H x' y⁻¹ * _ = ev F x' y at h
  rw [hy0] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hyne)

/-- Near a base point, every point of `W` can be moved into the fibre over that base point. -/
theorem local_move (F : Polynomial (MvPolynomial (Fin m) ℝ)) (D : Set (Base m)) (hD : IsOpen D)
    (x : Base m) (hx : x ∈ D)
    (hl : MvPolynomial.eval x (F.coeff F.natDegree) ≠ 0)
    (hs : ∀ y, ev F x y = 0 → ev (Polynomial.derivative F) x y ≠ 0) :
    ∀ᶠ x' in 𝓝 x, ∀ y, (x', y) ∈ {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} →
      ∃ y', JoinedIn {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} (x', y) (x, y') := by
  set W := {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} with hW
  have hWo : IsOpen W :=
    (hD.preimage continuous_fst).inter (isOpen_ne_fun (continuous_ev F) continuous_const)
  have horiz : ∀ y₁, ev F x y₁ ≠ 0 → ∃ ε > 0, ∀ x' ∈ Metric.ball x ε, ∀ y ∈ Metric.ball y₁ ε,
      JoinedIn W (x', y) (x, y) := by
    intro y₁ hy₁
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hWo (x, y₁) ⟨hx, hy₁⟩
    rw [← ball_prod_same] at hb
    exact ⟨ε, hε, fun x' hx' y hy => hseg (fun u hu => hb ⟨segment_ball hx' hu, hy⟩)⟩
  have hpt : ∀ y₀ : ℝ, ∀ᶠ z : Base m × ℝ in 𝓝 (x, y₀),
      z.1 ∈ univ ∧ ((z.1, z.2) ∈ W → ∃ y', JoinedIn W (z.1, z.2) (x, y')) := by
    intro y₀
    by_cases h0 : ev F x y₀ = 0
    · have hopen : IsOpen {z : Base m × ℝ | z.1 ∈ D ∧ ev (Polynomial.derivative F) z.1 z.2 ≠ 0} :=
        (hD.preimage continuous_fst).inter
          (isOpen_ne_fun (continuous_ev _) continuous_const)
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x, y₀) ⟨hx, hs y₀ h0⟩
      rw [← ball_prod_same] at hb
      -- at most one root in the interval
      have huniq : ∀ x' ∈ Metric.ball x ε, ∀ a ∈ Metric.ball y₀ ε, ∀ b ∈ Metric.ball y₀ ε,
          a < b → ev F x' a = 0 → ev F x' b = 0 → False := by
        intro x' hx' a ha b hb' hab hfa hfb
        obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero
          (f := fun y => ev F x' y) (f' := fun y => ev (Polynomial.derivative F) x' y) hab
          (by unfold ev; fun_prop) (hfa.trans hfb.symm)
          (fun y _ => by
            have := (F.map (MvPolynomial.eval x')).hasDerivAt y
            rw [Polynomial.derivative_map] at this
            exact this)
        have hcb : c ∈ Metric.ball y₀ ε := by
          rw [Real.ball_eq_Ioo] at ha hb' ⊢
          exact ⟨ha.1.trans hc.1, hc.2.trans hb'.2⟩
        exact (hb (⟨hx', hcb⟩ : (x', c) ∈ Metric.ball x ε ×ˢ Metric.ball y₀ ε)).2 hc0
      have hxb : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
      have hyb : y₀ ∈ Metric.ball y₀ ε := Metric.mem_ball_self hε
      have hpb : y₀ + ε / 2 ∈ Metric.ball y₀ ε := by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith
      have hmb : y₀ - ε / 2 ∈ Metric.ball y₀ ε := by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith
      have hp0 : ev F x (y₀ + ε / 2) ≠ 0 := fun h =>
        huniq x hxb _ hyb _ hpb (by linarith) h0 h
      have hm0 : ev F x (y₀ - ε / 2) ≠ 0 := fun h =>
        huniq x hxb _ hmb _ hyb (by linarith) h h0
      obtain ⟨ε₁, hε₁, H₁⟩ := horiz _ hp0
      obtain ⟨ε₂, hε₂, H₂⟩ := horiz _ hm0
      have hnhds : Metric.ball x (min ε (min ε₁ ε₂)) ×ˢ Metric.ball y₀ (ε / 2) ∈ 𝓝 (x, y₀) :=
        prod_mem_nhds (Metric.ball_mem_nhds _ (by positivity)) (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [hnhds] with z hz
      refine ⟨mem_univ _, fun hzW => ?_⟩
      obtain ⟨x', y⟩ := z
      obtain ⟨hz₁, hz₂⟩ := hz
      change x' ∈ _ at hz₁
      change y ∈ _ at hz₂
      have hx₀ : x' ∈ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _) hz₁
      have hx₁ : x' ∈ Metric.ball x ε₁ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz₁
      have hx₂ : x' ∈ Metric.ball x ε₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz₁
      have hx'D : x' ∈ D := hzW.1
      have hy0 : ev F x' y ≠ 0 := hzW.2
      rw [Real.ball_eq_Ioo] at hz₂
      by_cases hup : ∀ u ∈ Icc y (y₀ + ε / 2), ev F x' u ≠ 0
      · refine ⟨y₀ + ε / 2, JoinedIn.trans ?_ (H₁ x' hx₁ _ (Metric.mem_ball_self hε₁))⟩
        refine vjoin (S := Icc y (y₀ + ε / 2)) ?_ (fun u hu => ⟨hx'D, hup u hu⟩)
        exact JoinedIn.of_segment_subset (segment_eq_Icc hz₂.2.le).subset
      · push Not at hup
        obtain ⟨a, ha, ha0⟩ := hup
        refine ⟨y₀ - ε / 2, JoinedIn.trans ?_ (H₂ x' hx₂ _ (Metric.mem_ball_self hε₂))⟩
        refine JoinedIn.symm (vjoin (S := Icc (y₀ - ε / 2) y) ?_ (fun u hu => ⟨hx'D, fun hu0 => ?_⟩))
        · exact JoinedIn.of_segment_subset (segment_eq_Icc hz₂.1.le).subset
        · have h1 : u < y := lt_of_le_of_ne hu.2 (fun e => hy0 (e ▸ hu0))
          refine huniq x' hx₀ u ?_ a ?_ (h1.trans_le ha.1) hu0 ha0
          · rw [Real.ball_eq_Ioo]; constructor <;> linarith [hu.1, hu.2, hz₂.2]
          · rw [Real.ball_eq_Ioo]; constructor <;> linarith [ha.1, ha.2, hz₂.1]
    · obtain ⟨ε, hε, H⟩ := horiz y₀ h0
      have hnhds : Metric.ball x ε ×ˢ Metric.ball y₀ ε ∈ 𝓝 (x, y₀) :=
        prod_mem_nhds (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ hε)
      filter_upwards [hnhds] with z hz
      exact ⟨mem_univ _, fun _ => ⟨z.2, H z.1 hz.1 z.2 hz.2⟩⟩
  obtain ⟨R, hR, ε, hε, hbd⟩ := bounded_roots F x hl
  have hcomp := (isCompact_Icc (a := -R) (b := R)).eventually_forall_of_forall_eventually
    (x₀ := x) (P := fun x' y => x' ∈ univ ∧ ((x', y) ∈ W → ∃ y', JoinedIn W (x', y) (x, y')))
    (fun y _ => hpt y)
  obtain ⟨δ, hδ, hDb⟩ := Metric.isOpen_iff.mp hD x hx
  filter_upwards [hcomp, Metric.ball_mem_nhds x hε, Metric.ball_mem_nhds x hδ] with x' h₁ h₂ h₃ y hy
  by_cases hyR : y ∈ Icc (-R) R
  · exact (h₁ y hyR).2 hy
  · have hyR' : R ≤ |y| := by
      by_contra hlt
      exact hyR (abs_le.mp (not_le.mp hlt).le)
    exact ⟨y, hseg (fun u hu => ⟨hDb (segment_ball h₃ hu), hbd u (segment_ball h₂ hu) y hyR'⟩)⟩

theorem finRep_step (F : Polynomial (MvPolynomial (Fin m) ℝ)) (D : Set (Base m)) (hD : IsOpen D)
    (hl : ∀ x ∈ D, MvPolynomial.eval x (F.coeff F.natDegree) ≠ 0)
    (hs : ∀ x ∈ D, ∀ y, ev F x y = 0 → ev (Polynomial.derivative F) x y ≠ 0)
    (hfin : FinRep D) : FinRep {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} := by
  have hmove := fun x hx => local_move F D hD x hx (hl x hx) (hs x hx)
  set W := {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} with hW
  have hWo : IsOpen W :=
    (hD.preimage continuous_fst).inter (isOpen_ne_fun (continuous_ev F) continuous_const)
  obtain ⟨T, hT, hTD⟩ := hfin
  choose L hLfin hL using fun t : Base m => finRep_line (F.map (MvPolynomial.eval t))
  refine ⟨⋃ t ∈ T, (fun y => (t, y)) '' L t, hT.biUnion (fun t _ => (hLfin t).image _), ?_⟩
  intro z hz
  obtain ⟨t, ht, hzt⟩ := hTD z.1 hz.1
  have htD : t ∈ D := hzt.target_mem
  obtain ⟨γ, hγ⟩ := hzt
  let S : Set unitInterval := {s | ∃ y', JoinedIn W z (γ s, y')}
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨y', hy'⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hWo _ hy'.target_mem
    rw [← ball_prod_same] at hb
    have hev : ∀ᶠ s' in 𝓝 s, γ s' ∈ Metric.ball (γ s) ε :=
      γ.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hev] with s' hs'
    exact ⟨y', hy'.trans (hseg (fun u hu =>
      hb ⟨segment_ball hs' hu, Metric.mem_ball_self hε⟩)).symm⟩
  have hSc : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hsS
    have hev := γ.continuous.continuousAt.eventually (hmove (γ s) (hγ s))
    filter_upwards [hev] with s' hs' hmem
    obtain ⟨y', hy'⟩ := hmem
    obtain ⟨y'', hy''⟩ := hs' y' hy'.target_mem
    exact hsS ⟨y'', hy'.trans hy''⟩
  have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨0, z.2, by
    rw [γ.source]; exact JoinedIn.refl hz⟩
  have h1 : (1 : unitInterval) ∈ S := hSu ▸ mem_univ _
  obtain ⟨y', hy'⟩ := h1
  rw [γ.target] at hy'
  obtain ⟨l, hl', hjl⟩ := hL t y' hy'.target_mem.2
  exact ⟨(t, l), mem_biUnion ht (mem_image_of_mem _ hl'),
    hy'.trans (vjoin hjl (fun u hu => ⟨htD, hu⟩))⟩

end Local

/-- Nonvanishing points of a nonzero polynomial are dense. -/
theorem dense_ne {m : ℕ} (g : MvPolynomial (Fin m) ℝ) (hg : g ≠ 0) (x : Fin m → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ x' ∈ Metric.ball x ε, MvPolynomial.eval x' g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hg
  refine MvPolynomial.funext_set (fun i => Metric.ball (x i) ε) (fun i => ?_) (fun y hy => ?_)
  · rw [Real.ball_eq_Ioo]
    exact Ioo_infinite (by linarith)
  · rw [map_zero]
    apply hcon
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => hy i (mem_univ i)

theorem finRep_poly : ∀ (m : ℕ) (f : MvPolynomial (Fin m) ℝ),
    FinRep {x : Fin m → ℝ | MvPolynomial.eval x f ≠ 0} := by
  intro m
  induction m with
  | zero =>
    intro f
    exact ⟨univ, Set.toFinite _, fun x hx => ⟨x, mem_univ _, JoinedIn.refl hx⟩⟩
  | succ m ih =>
    intro f
    by_cases hf : f = 0
    · exact ⟨∅, finite_empty, fun x hx => absurd (by simp [hf]) hx⟩
    let P := MvPolynomial.finSuccEquiv ℝ m f
    have hP : P ≠ 0 := fun h => hf ((MvPolynomial.finSuccEquiv ℝ m).injective (h.trans (map_zero _).symm))
    obtain ⟨F, g, hg, H⟩ := alg P hP
    let D : Set (Fin m → ℝ) := {x | MvPolynomial.eval x g ≠ 0}
    have hDo : IsOpen D := isOpen_ne_fun (MvPolynomial.continuous_eval g) continuous_const
    obtain ⟨T, hT, hTW⟩ := finRep_step F D hDo (fun x hx => (H _ hx).1)
      (fun x hx => (H _ hx).2.1) (ih g)
    let c : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun z => Fin.cons z.2 z.1
    have hc : Continuous c := by
      refine continuous_pi (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [c] using continuous_snd
      · have hj : Continuous (fun z : (Fin m → ℝ) × ℝ => z.1 j) :=
          (continuous_apply j).comp continuous_fst
        simpa [c] using hj
    have hfc (z : (Fin m → ℝ) × ℝ) : MvPolynomial.eval (c z) f = ev P z.1 z.2 :=
      MvPolynomial.eval_eq_eval_mv_eval' z.1 z.2 f
    let W' : Set ((Fin m → ℝ) × ℝ) := {z | ev P z.1 z.2 ≠ 0}
    have hW'o : IsOpen W' := isOpen_ne_fun (continuous_ev P) continuous_const
    refine ⟨c '' T, hT.image c, fun x hx => ?_⟩
    let z : (Fin m → ℝ) × ℝ := (Fin.tail x, x 0)
    have hzx : c z = x := Fin.cons_self_tail x
    have hz : z ∈ W' := by
      change ev P z.1 z.2 ≠ 0
      rw [← hfc, hzx]; exact hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hW'o z hz
    rw [← ball_prod_same] at hb
    obtain ⟨x', hx', hgx'⟩ := dense_ne g hg z.1 hε
    have hj₁ : JoinedIn W' (x', z.2) (z.1, z.2) :=
      hseg (fun u hu => hb ⟨segment_ball hx' hu, Metric.mem_ball_self hε⟩)
    have hmem : (x', z.2) ∈ {z : Base m × ℝ | z.1 ∈ D ∧ ev F z.1 z.2 ≠ 0} :=
      ⟨hgx', fun h => hj₁.source_mem (((H _ hgx').2.2 z.2).mpr h)⟩
    obtain ⟨t, ht, hj₂⟩ := hTW _ hmem
    have hj₃ : JoinedIn W' (x', z.2) t :=
      hj₂.mono (fun w hw h => hw.2 (((H _ hw.1).2.2 w.2).mp h))
    have hj := (hj₁.symm.trans hj₃).map hc
    refine ⟨c t, mem_image_of_mem c ht, ?_⟩
    rw [← hzx]
    refine hj.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    change MvPolynomial.eval (c w) f ≠ 0
    rw [hfc]; exact hw

open OMA.S_mo_275675

theorem finRep_realization (n : ℕ) (s : OrientationPattern n) : FinRep (realization s) := by
  classical
  let e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv
  let Φ : (Fin (n * 2) → ℝ) → (Fin n → Point) := fun x i => (x (e (i, 0)), x (e (i, 1)))
  have hΦ : Continuous Φ := by unfold Φ; fun_prop
  let X₁ : Fin n → MvPolynomial (Fin (n * 2)) ℝ := fun i => MvPolynomial.X (e (i, 0))
  let X₂ : Fin n → MvPolynomial (Fin (n * 2)) ℝ := fun i => MvPolynomial.X (e (i, 1))
  let d : IncreasingTriple n → MvPolynomial (Fin (n * 2)) ℝ := fun t =>
    (X₁ t.val.2.1 - X₁ t.val.1) * (X₂ t.val.2.2 - X₂ t.val.1) -
      (X₂ t.val.2.1 - X₂ t.val.1) * (X₁ t.val.2.2 - X₁ t.val.1)
  have hd (x : Fin (n * 2) → ℝ) (t : IncreasingTriple n) : MvPolynomial.eval x (d t) =
      areaDet (Φ x t.val.1) (Φ x t.val.2.1) (Φ x t.val.2.2) := by
    simp [d, X₁, X₂, Φ, areaDet]
  obtain ⟨T, hT, hTf⟩ := finRep_poly (n * 2) (∏ t, d t)
  refine ⟨Φ '' T, hT.image Φ, fun p hp => ?_⟩
  let x : Fin (n * 2) → ℝ := fun k => if (e.symm k).2 = 0 then (p (e.symm k).1).1
    else (p (e.symm k).1).2
  have hx : Φ x = p := by
    funext i
    simp [Φ, x]
  have hne (y : Fin (n * 2) → ℝ) :
      MvPolynomial.eval y (∏ t, d t) ≠ 0 ↔ GeneralPosition (Φ y) := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, true_imp_iff, hd]
    rfl
  obtain ⟨t, ht, γ, hγ⟩ := hTf x ((hne x).mpr (hx ▸ hp.1))
  refine ⟨Φ t, mem_image_of_mem Φ ht, ?_⟩
  rw [← hx]
  refine ⟨γ.map hΦ, fun u => ?_⟩
  have hgp : ∀ v, GeneralPosition (Φ (γ v)) := fun v => (hne _).mp (hγ v)
  refine ⟨hgp u, ?_⟩
  have hs : orientationPattern (Φ (γ 0)) = s := by rw [γ.source, hx]; exact hp.2
  rw [← hs]
  funext τ
  let δ : unitInterval → ℝ := fun v => MvPolynomial.eval (γ v) (d τ)
  have hδ : Continuous δ := (MvPolynomial.continuous_eval _).comp γ.continuous
  have hδ0 : ∀ v, δ v ≠ 0 := fun v => by
    change MvPolynomial.eval (γ v) (d τ) ≠ 0
    rw [hd]; exact hgp v τ
  have hsign : 0 < δ u ↔ 0 < δ 0 := by
    constructor
    · intro h
      by_contra h'
      obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hδ ⟨0, not_lt.mp h'⟩ ⟨u, h.le⟩
      exact hδ0 v hv
    · intro h
      by_contra h'
      obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hδ ⟨u, not_lt.mp h'⟩ ⟨0, h.le⟩
      exact hδ0 v hv
  simp only [δ, hd] at hsign
  exact decide_eq_decide.mpr hsign

theorem finite_components {X : Type*} [TopologicalSpace X] {S : Set X} (h : FinRep S) :
    Finite (ConnectedComponents S) := by
  obtain ⟨T, hT, hS⟩ := h
  have hT' : ((↑) ⁻¹' T : Set S).Finite := hT.preimage Subtype.val_injective.injOn
  have himg : ((ConnectedComponents.mk : S → ConnectedComponents S) '' ((↑) ⁻¹' T)).Finite :=
    hT'.image _
  refine Set.finite_univ_iff.mp (himg.subset (fun c _ => ?_))
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨t, ht, hj⟩ := hS x.val x.property
  refine ⟨⟨t, hj.target_mem⟩, ht, ?_⟩
  exact ConnectedComponents.coe_eq_coe'.mpr
    (pathComponent_subset_component _ hj.joined_subtype)

end OMA.P_mo_275675_R1_H1

theorem OMA.solution : OMA.R_mo_275675_R1.H1 := fun n s =>
  OMA.P_mo_275675_R1_H1.finite_components (OMA.P_mo_275675_R1_H1.finRep_realization n s)
