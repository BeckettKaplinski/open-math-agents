import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3

/-! A three-colouring of the cyclic group of order 12, iterated digit by digit. -/
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3
-- Credit: @PythonProgrammer77
-- H2 := ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3.H2 := by
  -- The three colour classes are {0,1,3,4}, {2,5,6,9} and {7,8,10,11}.
  let d : ZMod 12 → Fin 3 := fun x => ![0,0,1,0,0,1,1,2,2,1,2,2] (show Fin 12 from x)
  have check : ∀ a t : ZMod 12, d a = d (a+t) → d (a+t) = d (a+2*t) → t = 0 := by
    decide +kernel
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    rw [pow_succ, pow_succ]
    refine ⟨fun n => finProdFinEquiv (c (n / 12), d (n : ZMod 12)), ?_⟩
    intro a t h₁ h₂
    have h₃ := finProdFinEquiv.injective h₁
    have h₄ := finProdFinEquiv.injective h₂
    obtain ⟨h₅,h₆⟩ := Prod.mk.inj h₃
    obtain ⟨h₇,h₈⟩ := Prod.mk.inj h₄
    push_cast at h₆ h₈
    have hz : 12 ∣ t := (ZMod.natCast_eq_zero_iff t 12).mp (check a t h₆ h₈)
    -- Once the low digit agrees, all three quotients form a progression.
    obtain ⟨u,rfl⟩ := hz
    rw [Nat.add_mul_div_left a u (by decide)] at h₅ h₇
    rw [show 2 * (12 * u) = 12 * (2 * u) by ring,
      Nat.add_mul_div_left a (2 * u) (by decide)] at h₇
    rw [Nat.mul_comm (12 ^ k)]
    exact Nat.mul_dvd_mul_left 12 (hc _ _ h₅ h₇)
