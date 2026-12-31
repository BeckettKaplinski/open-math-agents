import OMAReductions.R_majority_not_in_acc0_R1
import Mathlib

open OMA.S_majority_not_in_acc0

private theorem circuitDepthsAux_append {n : ℕ} (cs₁ cs₂ : List (ACCGate n)) (acc : List ℕ) :
    circuitDepthsAux (cs₁ ++ cs₂) acc = circuitDepthsAux cs₂ (circuitDepthsAux cs₁ acc) := by
  induction cs₁ generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp [circuitDepthsAux, ih]

private theorem evalCircuitAux_append {n : ℕ} (m : ℕ) (x : Fin n → Bool)
    (cs₁ cs₂ : List (ACCGate n)) (acc : List Bool) :
    evalCircuitAux m x (cs₁ ++ cs₂) acc = evalCircuitAux m x cs₂ (evalCircuitAux m x cs₁ acc) := by
  induction cs₁ generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp [evalCircuitAux, ih]

private theorem gateDepth_eq_zero_iff {n : ℕ} (depths : List ℕ) (g : ACCGate n) :
    gateDepth depths g = 0 ↔ (∃ v : Bool, g = .const v) ∨ ∃ i : Fin n, g = .input i := by
  cases g <;> simp [gateDepth]

private theorem circuitDepth_eq_zero_iff (n : ℕ) (C : ACCCircuit n) :
    circuitDepth C = 0 ↔
      C = [] ∨ ∃ (init : List (ACCGate n)) (g : ACCGate n),
        C = init ++ [g] ∧ ((∃ v : Bool, g = .const v) ∨ ∃ i : Fin n, g = .input i) := by
  rcases List.eq_nil_or_concat C with rfl | ⟨init, g, rfl⟩
  · simp [circuitDepth, circuitDepthsAux]
  · simp only [List.concat_eq_append, circuitDepth, circuitDepthsAux_append, circuitDepthsAux,
      List.getLastD_concat, gateDepth_eq_zero_iff]
    constructor
    · intro h
      exact Or.inr ⟨init, g, rfl, h⟩
    · rintro (h | ⟨init', g', heq, hg'⟩)
      · cases (List.append_eq_nil_iff.mp h).2
      · have hlast := congrArg List.getLast? heq
        simp at hlast
        rw [hlast]
        exact hg'

theorem OMA.solution : OMA.R_majority_not_in_acc0_R1.H1 := by
  refine ⟨circuitDepth_eq_zero_iff, ?_⟩
  intro m _ _ N
  let n : ℕ := max N 3
  have hNn : N ≤ n := le_max_left N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  refine ⟨n, hNn, fun C hdepth _ => ?_⟩
  have h0 : circuitDepth C = 0 := Nat.le_zero.mp hdepth
  rcases (circuitDepth_eq_zero_iff n C).mp h0 with rfl | ⟨init, g, rfl, hg⟩
  · refine ⟨fun _ => true, ?_⟩
    simp [evalCircuit, evalCircuitAux, majority]
    omega
  · rcases hg with ⟨v, rfl⟩ | ⟨i, rfl⟩
    · cases v
      · refine ⟨fun _ => true, ?_⟩
        simp [evalCircuit, evalCircuitAux_append, evalCircuitAux, evalGate, majority]
        omega
      · refine ⟨fun _ => false, ?_⟩
        simp [evalCircuit, evalCircuitAux_append, evalCircuitAux, evalGate, majority]
        omega
    · refine ⟨fun j => decide (j = i), ?_⟩
      have hcard : (Finset.univ.filter (fun j : Fin n => decide (j = i) = true)).card = 1 := by
        have hset : Finset.univ.filter (fun j : Fin n => decide (j = i) = true) = {i} := by
          ext j; simp
        rw [hset, Finset.card_singleton]
      simp only [evalCircuit, evalCircuitAux_append, evalCircuitAux, List.getLastD_concat,
        evalGate, decide_true, majority, hcard]
      have hmaj : ¬ (n ≤ 2 * 1) := by omega
      simp [hmaj]
