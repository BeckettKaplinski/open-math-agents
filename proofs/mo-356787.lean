import OMAStatements.S_mo_356787
open OMA.S_mo_356787

open MeasureTheory ProbabilityTheory

def counterA : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 1], ![-5, -2], ![-2, 3], ![-1, 4]]

def counterEps : Fin 4 → ℝ := ![-1, 1, 1, -1]

def counterEta : Fin 4 → ℝ := ![-1, -1, 1, 1]

lemma counterA_tA :
    counterA.transpose * counterA = (30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [counterA] <;> norm_num

lemma counterA_gram_00 :
    gram counterA 0 0 = 1 := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp [counterA]

lemma counterA_hasTwoEigenvalues :
    hasTwoEigenvalues (gram counterA) 30 0 := by
  refine ⟨le_refl 0, by norm_num, ?_, ?_, ?_⟩
  · simp only [gram, zero_smul, sub_zero, sub_mul, smul_mul_assoc, one_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc counterA counterA.transpose counterA, counterA_tA]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  all_goals
    intro h
    have g := congr_fun (congr_fun h 0) 0
    simp [counterA_gram_00] at g

lemma counterEps_isSign : isSign counterEps := by
  intro i
  fin_cases i <;> simp [counterEps]

lemma counterEta_isSign : isSign counterEta := by
  intro i
  fin_cases i <;> simp [counterEta]

lemma counter_score_lt :
    eigScore (gram counterA) counterEps <
    eigScore (gram counterA) counterEta := by
  simp only [eigScore, gram, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  simp [counterA, counterEps, counterEta]
  norm_num

lemma gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Ioo a b) := by
  apply pos_iff_ne_zero.mpr
  intro h
  have e := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Ioo] at e
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' e

lemma counterEta_prob_zero :
    orthantProbability counterA counterEta = 0 := by
  unfold orthantProbability normalProduct
  have hsub :
      {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ counterEta i * (counterA.mulVec z) i} ⊆
        Set.univ.pi (fun _ : Fin 2 => ({0} : Set ℝ)) := by
    intro z hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    simp [counterEta, counterA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    have hz1 : z 1 = 0 := by linarith
    have hz0 : z 0 = 0 := by linarith
    intro j _
    fin_cases j <;> simp [hz0, hz1]
  haveI := nullSingletonClass_gaussianReal (μ:=0) one_ne_zero
  exact measure_mono_null hsub (by rw [Measure.pi_pi]; simp)

lemma counterEps_prob_pos :
    0 < orthantProbability counterA counterEps := by
  unfold orthantProbability normalProduct
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Ioo (-5 / 2 : ℝ) (-2), Set.Ioo (-1 : ℝ) (-3 / 4)]
  have hsub :
      box ⊆ {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ counterEps i * (counterA.mulVec z) i} := by
    intro z hz i
    have hx : z 0 ∈ Set.Ioo (-5 / 2 : ℝ) (-2) := hz 0 (Set.mem_univ 0)
    have hy : z 1 ∈ Set.Ioo (-1 : ℝ) (-3 / 4) := hz 1 (Set.mem_univ 1)
    fin_cases i <;>
      simp [counterEps, counterA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_succ]
  exact ⟨gaussianReal_Ioo_pos (by norm_num), gaussianReal_Ioo_pos (by norm_num)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356787.main) := by
  intro hmain
  have hle := hmain 4 2 counterA 30 0 counterA_hasTwoEigenvalues
    counterEps counterEta counterEps_isSign counterEta_isSign counter_score_lt
  rw [counterEta_prob_zero] at hle
  exact not_lt_of_ge hle counterEps_prob_pos
