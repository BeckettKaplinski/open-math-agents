import OMAStatements.S_mo_72370_c2

open MeasureTheory Set Filter OMA.S_mo_72370_c2
open scoped Topology ENNReal

namespace DriftExample

def X (t ω : ℝ) := ω + t

theorem diffusion : Diffusion Measure.dirac X (fun _ => inferInstance) := by
  refine ⟨⟨monotone_const, fun _ => le_rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t _
    exact measurable_id.add measurable_const
  · intro s hs
    simp only [Measure.dirac_apply' _ hs]
    exact measurable_const.indicator hs
  · intro x
    simp [X]
  · intro τ _ _ B hB _ x h _ D _
    classical
    rw [← lintegral_indicator hB, lintegral_dirac]
    simp [Measure.dirac_apply, Set.indicator, X, add_assoc, ite_and]
  · intro ω
    exact (continuous_const.add continuous_id).continuousOn

theorem noHit (x : ℝ) (hx : 0 ≤ x) :
    reach Measure.dirac X (Iio 0) x = 0 := by
  have hn : x ∉ {ω | ∃ t : ℝ, 0 ≤ t ∧ X t ω ∈ Iio 0} := by
    rintro ⟨t, ht, h⟩
    exact (not_lt_of_ge (add_nonneg hx ht)) h
  simp only [reach, Measure.dirac_apply, Set.indicator_of_notMem hn, ENNReal.toReal_zero]

theorem pde (x : ℝ) (hx : x ∈ (Iio (0 : ℝ))ᶜ) :
    HasGenerator Measure.dirac X (reach Measure.dirac X (Iio 0)) x 0 := by
  have h := le_of_not_gt (show ¬ x < 0 from hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [integral_dirac, noHit x h, noHit (X t x) (add_nonneg h (le_of_lt ht))]
  simp

end DriftExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72370_c2.main) := by
  intro claim
  have result := claim ℝ ℝ Measure.dirac DriftExample.X
    (fun _ => inferInstance) (Iio 0) DriftExample.diffusion isOpen_Iio
  have hb := result.2 0 (by simp)
  rw [DriftExample.noHit 0 le_rfl] at hb
  exact zero_ne_one hb
