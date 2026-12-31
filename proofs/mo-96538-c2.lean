import OMAStatements.S_mo_96538_c2

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_96538_c2
open scoped ENNReal symmDiff
noncomputable section
namespace BowenExample

abbrev D := Fin 3
abbrev X := ℤ → D
def p : Measure D := (PMF.uniformOfFintype D).toMeasure
instance : IsProbabilityMeasure p := by unfold p; infer_instance
def m : Measure X := Measure.infinitePi (fun _ : ℤ => p)
instance : IsProbabilityMeasure m := by unfold m; infer_instance
def S : X ≃ₜ X where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma coords : iIndepFun (fun i : ℤ => fun x : X => x i) m :=
  iIndepFun_infinitePi (P := fun _ : ℤ => p) (X := fun _ => id) (fun _ => measurable_id)

lemma mp : MeasurePreserving S m m := by
  refine ⟨S.continuous.measurable, ?_⟩
  have h := coords.precomp (g := fun i : ℤ => i + 1) (by intro i j h; exact add_right_cancel h)
  have he := h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)
  simp only [m, Measure.infinitePi_map_eval] at he
  exact he

lemma iter (n : ℕ) (x : X) (i : ℤ) : S^[n] x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change S^[n] x (i+1) = _
    rw [ih]
    congr 1
    omega

/-- A sufficiently large shift separates the two finite coordinate windows. -/
lemma separate (C : Set X) (hc : C ∈ measurableCylinders (fun _ : ℤ => D)) :
    ∃ n : ℕ, m (C ∩ (S^[n] ⁻¹' C)) = m C * m C := by
  obtain ⟨I, U, hu, rfl⟩ := (mem_measurableCylinders C).mp hc
  obtain ⟨a, ha⟩ := I.finite_toSet.bddAbove
  obtain ⟨b, hb⟩ := I.finite_toSet.bddBelow
  let n := (a - b).toNat + 1
  let J := I.image (fun i => i + (n : ℤ))
  have hd : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,hji,rfl⟩ := Finset.mem_image.mp hj
    have h₁ := ha (show j + (n : ℤ) ∈ (I : Set ℤ) from hi)
    have h₂ := hb hji
    unfold n at h₁
    omega
  let g : (J → D) → (I → D) := fun y i => y ⟨i.val + n, Finset.mem_image_of_mem _ i.property⟩
  have he : S^[n] ⁻¹' (cylinder (α := fun _ : ℤ => D) I U) =
      (fun x : X => fun j : J => x j) ⁻¹' (g ⁻¹' U) := by
    ext x
    change (fun i : I => S^[n] x i) ∈ U ↔ (fun i : I => x (i.val + n)) ∈ U
    simp only [iter]
  refine ⟨n, ?_⟩
  have hh := (coords.indepFun_finset I J hd (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul
    U (g ⁻¹' U) hu (hu.preimage (show Measurable g by unfold g; fun_prop))
  rw [← he, (mp.iterate n).measure_preimage hu.cylinder.nullMeasurableSet] at hh
  exact hh

/-- Approximate an invariant event by a cylinder to get P(E) ≤ P(E)². -/
lemma erg : Ergodic S m := by
  refine ⟨mp, ⟨?_⟩⟩
  intro E hE hInv
  rw [eventuallyConst_set']
  suffices m E = 0 ∨ m Eᶜ = 0 by simpa using this
  have bound : m.real E ≤ m.real E * m.real E := by
    by_contra! h
    let ε := (m.real E - m.real E * m.real E) / 5
    have hp : 0 < ε := by unfold ε; linarith
    obtain ⟨C,hc,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := m) (isSetRing_measurableCylinders (α := fun _ : ℤ => D))
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
        isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
      generateFrom_measurableCylinders.symm hE (ENNReal.ofReal_pos.mpr hp)
    have hd : m.real (C ∆ E) < ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp he
    have hC := MeasurableSet.of_mem_measurableCylinders hc
    have hdiff := (le_abs_self _).trans
      (abs_measureReal_sub_le_measureReal_symmDiff (μ := m) hC.nullMeasurableSet hE.nullMeasurableSet)
    obtain ⟨n,hn⟩ := separate C hc
    have inv : S^[n] ⁻¹' E = E := by
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ, preimage_comp, ih, hInv]
    have sub : E ⊆ (C ∩ (S^[n] ⁻¹' C)) ∪ ((C ∆ E) ∪ (S^[n] ⁻¹' (C ∆ E))) := by
      rw [preimage_symmDiff, inv]
      intro x hx
      simp only [mem_union, mem_inter_iff, mem_symmDiff]
      tauto
    have hl := (measureReal_mono (μ := m) sub).trans (measureReal_union_le _ _)
    have hu := measureReal_union_le (μ := m) (C ∆ E) (S^[n] ⁻¹' (C ∆ E))
    have eq : m.real (S^[n] ⁻¹' (C ∆ E)) = m.real (C ∆ E) :=
      congrArg ENNReal.toReal ((mp.iterate n).measure_preimage
        (hC.symmDiff hE).nullMeasurableSet)
    rw [eq] at hu
    have eq' : m.real (C ∩ (S^[n] ⁻¹' C)) = m.real C * m.real C := by
      simp only [measureReal_def, hn, ENNReal.toReal_mul]
    rw [eq'] at hl
    have hmul := mul_le_mul_of_nonneg_right hdiff
      (add_nonneg (measureReal_nonneg (μ := m) (s := C)) (measureReal_nonneg (μ := m) (s := E)))
    have htwo := mul_le_mul_of_nonneg_left
      (add_le_add (measureReal_le_one (μ := m) (s := C)) (measureReal_le_one (μ := m) (s := E)))
      (measureReal_nonneg (μ := m) (s := C ∆ E))
    unfold ε at hd
    linarith
  by_cases hz : m E = 0
  · exact Or.inl hz
  right
  have hp : 0 < m.real E := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have h1 : 1 ≤ m.real E := (mul_le_mul_iff_right₀ hp).mp (by simpa using bound)
  have h0 : m.real Eᶜ = 0 := by
    rw [measureReal_compl hE, probReal_univ]
    linarith [measureReal_le_one (μ := m) (s := E)]
  simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h0

section Geometry
local instance baseMetric : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
/-- The spacing of adjacent labels exceeds the diameter in the auxiliary metric. -/
def w : ℝ := Metric.diam (univ : Set X) + 1
def radius : ℝ := 2 * w
def label (x : X) : ℝ := w * (x 0).val
abbrev metric : MetricSpace X :=
  (MetricSpace.induced (fun x : X => (x, label x)) (fun _ _ h => congrArg Prod.fst h)
    inferInstance).replaceTopology (isEmbedding_graph (f := label)
      ((continuous_of_discreteTopology (f := fun i : D => w * (i.val : ℝ))).comp
        (continuous_apply 0))).eq_induced
lemma wp : 0 < w := by unfold w; linarith [Metric.diam_nonneg (s := (univ : Set X))]
def near (i : D) : Set D := {j | i = 1 ∨ j = 1 ∨ i = j}
lemma close (x y : X) :
    @dist X metric.toDist x y < radius ↔ y 0 ∈ near (x 0) := by
  change max (dist x y) (dist (label x) (label y)) < radius ↔ _
  have hd := Metric.dist_le_diam_of_mem (isCompact_univ (X := X)).isBounded
    (mem_univ x) (mem_univ y)
  have hx : dist x y < radius := by unfold radius w; linarith [dist_nonneg (x := x) (y := y)]
  rw [max_lt_iff, and_iff_right hx, Real.dist_eq, abs_lt]
  unfold label radius near
  generalize x 0 = i
  generalize y 0 = j
  fin_cases i <;> fin_cases j <;> norm_num [D, Fin.ext_iff] <;> (try intro h) <;> (try apply And.intro) <;> linarith [wp]
end Geometry

lemma atom (i : D) : p.real {i} = 1 / 3 := by
  rw [measureReal_def, p, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.uniformOfFintype_apply, D]

lemma mass (i : D) : p.real (near i) = if i = 1 then 1 else 2 / 3 := by
  by_cases hi : i = 1
  · have he : near i = univ := by ext; simp [near, hi]
    rw [he, probReal_univ, if_pos hi]
  rw [if_neg hi]
  obtain ⟨j,hj⟩ : ∃ j : D, near i = ({j} : Set D)ᶜ := by
    fin_cases i
    · exact ⟨2, by ext k; fin_cases k <;> norm_num [near, D, Fin.ext_iff]⟩
    · exact (hi rfl).elim
    · exact ⟨0, by ext k; fin_cases k <;> norm_num [near, D, Fin.ext_iff]⟩
  rw [hj, measureReal_compl (measurableSet_singleton _), probReal_univ, atom]
  norm_num

def q (i : D) : ℝ := if i = 1 then 1 / 3 else 1 / 2

lemma mean : (∫ x, q (x 0) ∂m) = 4 / 9 := by
  have ev : MeasurePreserving (Function.eval 0) m p :=
    measurePreserving_eval_infinitePi (fun _ : ℤ => p) 0
  have cq : Continuous q := continuous_of_discreteTopology
  have iq : Integrable q p := cq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  change (∫ x, q (Function.eval 0 x) ∂m) = _
  rw [← integral_map ev.measurable.aemeasurable cq.aestronglyMeasurable, ev.map_eq, integral_fintype iq]
  simp only [D, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, atom, smul_eq_mul]
  norm_num [q, Fin.ext_iff]

local instance chosen : MetricSpace X := metric

def A : Set X := {x | x 0 = 1}

def tailMass (n : ℕ) (x : X) : ℝ :=
  ∏ i ∈ Finset.Ico (1 : ℤ) n, p.real (near (x i))

lemma tail_pos (n : ℕ) (x : X) : 0 < tailMass n x := by
  apply Finset.prod_pos
  intro i _
  rw [mass]
  split <;> norm_num

def block (n : ℕ) (x : X) (U : Set D) : Set X :=
  {y | y 0 ∈ U ∧ ∀ i : ℤ, 1 ≤ i → i < n → y i ∈ near (x i)}

/-- The factors from times 1 through n − 1 are common to both measures. -/
lemma block_mass (n : ℕ) (x : X) (U : Set D) :
    m.real (block n x U) = p.real U * tailMass n x := by
  let I := Finset.Ico (1 : ℤ) n
  let t := fun i : ℤ => if i = 0 then U else near (x i)
  have e : block n x U = (↑(insert 0 I : Finset ℤ) : Set ℤ).pi t := by
    ext y
    simp only [block, Set.mem_ofPred, Set.mem_pi, Finset.mem_coe, Finset.mem_insert, I, Finset.mem_Ico]
    constructor
    · rintro ⟨hy,ht⟩ i (rfl | ⟨hi,hi'⟩)
      · simpa [t] using hy
      · simpa [t, show i ≠ 0 by omega] using ht i hi hi'
    · intro h
      refine ⟨by simpa [t] using h 0 (Or.inl rfl), ?_⟩
      intro i hi hi'
      simpa [t, show i ≠ 0 by omega] using h i (Or.inr ⟨hi,hi'⟩)
  rw [e, measureReal_def, m, Measure.infinitePi_pi _ (fun i _ => Set.toFinite (t i) |>.measurableSet),
    ENNReal.toReal_prod, Finset.prod_insert (by simp [I])]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have h := (Finset.mem_Ico.mp hi).1
    simp [t, show i ≠ 0 by omega, measureReal_def]

lemma ball_eq (n : ℕ) (hn : 0 < n) (x : X) :
    bowenBall S n radius x = block n x (near (x 0)) := by
  ext y
  change (∀ i : ℕ, i < n → dist (S^[i] x) (S^[i] y) < radius) ↔ _
  simp only [close, iter, zero_add, block, Set.mem_ofPred]
  constructor
  · intro h
    refine ⟨by simpa using h 0 hn, ?_⟩
    intro i hi hi'
    simpa [Int.toNat_of_nonneg (show 0 ≤ i by omega)] using h i.toNat (by omega)
  · rintro ⟨h0,ht⟩ i hi
    by_cases h : i = 0
    · simpa [h] using h0
    · exact ht i (by omega) (by omega)

lemma both (n : ℕ) (hn : 0 < n) (x : X) :
    0 < m (bowenBall S n radius x) ∧ f S m A radius n x = q (x 0) := by
  have e : A ∩ block n x (near (x 0)) = block n x {1} := by
    ext y
    simp only [A, block, mem_inter_iff, Set.mem_ofPred, mem_singleton_iff, near]
    tauto
  have ht := tail_pos n x
  unfold f
  rw [ball_eq n hn, e]
  constructor
  · suffices h : 0 < m.real (block n x (near (x 0))) from (ENNReal.toReal_pos_iff.mp h).1
    rw [block_mass, mass]
    split <;> positivity
  · change m.real _ / m.real _ = _
    rw [block_mass, block_mass, atom, mass, mul_div_mul_right _ _ ht.ne']
    unfold q
    split <;> norm_num

end BowenExample

open BowenExample in
theorem OMA.solution : type_of% @OMA.S_mo_96538_c2.main := by
  letI : MetricSpace X := metric
  have ev : MeasurePreserving (Function.eval 0) m p :=
    measurePreserving_eval_infinitePi (fun _ : ℤ => p) 0
  have ha : m A = p {1} := ev.measure_preimage (measurableSet_singleton 1).nullMeasurableSet
  refine ⟨X, metric, inferInstance, inferInstance, inferInstance, S, m, inferInstance, A, radius,
    erg, (measurableSet_singleton 1).preimage ev.measurable, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact (ENNReal.toReal_pos_iff.mp (show 0 < p.real {1} by rw [atom]; norm_num)).1
  · rw [ha]; exact atom 1
  · unfold radius; linarith [wp]
  · intro n hn
    refine ⟨fun x => (both n hn x).1, ?_⟩
    rw [show f S m A radius n = fun x => q (x 0) from funext fun x => (both n hn x).2]
    exact mean
