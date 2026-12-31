import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1
import Mathlib

/-!
Step `Transcendental.transcendental_gompertzConstant.R1.H2`: `aeval (-x) p = aeval x (p.comp (-X))`
and `p ↦ p.comp (-X)` is an involution, so `aeval (-x)` is injective when `aeval x` is.
-/

open Polynomial in
theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H2 := by
  intro x h
  rw [transcendental_iff_injective] at h ⊢
  intro p q hpq
  have hpq' : aeval x (p.comp (-X)) = aeval x (q.comp (-X)) := by
    simpa [aeval_comp] using hpq
  simpa [comp_assoc] using
    congrArg (fun r : ℚ[X] => r.comp (-X)) (h hpq')
