import OMAStatements.S_wpc_thomas_yau_conjecture

namespace OMA.S_wpc_thomas_yau_conjecture

private theorem phase_unique (a₁ b₁ a₂ b₂ R : Int)
    (h1 : a₁ * a₁ + b₁ * b₁ = R)
    (h2 : a₂ * a₂ + b₂ * b₂ = R)
    (h12 : a₁ * a₂ + b₁ * b₂ = R) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsq : (a₁ - a₂) * (a₁ - a₂) + (b₁ - b₂) * (b₁ - b₂) = 0 := by
    have e1 : (a₁ - a₂) * (a₁ - a₂) = a₁ * a₁ - 2 * (a₁ * a₂) + a₂ * a₂ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a₂ a₁]
      omega
    have e2 : (b₁ - b₂) * (b₁ - b₂) = b₁ * b₁ - 2 * (b₁ * b₂) + b₂ * b₂ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b₂ b₁]
      omega
    omega
  have hnn : ∀ x : Int, 0 ≤ x * x := by
    intro x
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have hsq : (-x) * (-x) = x * x := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← hsq]
      exact Int.mul_nonneg hnx hnx
  have ha_nn : 0 ≤ (a₁ - a₂) * (a₁ - a₂) := hnn (a₁ - a₂)
  have hb_nn : 0 ≤ (b₁ - b₂) * (b₁ - b₂) := hnn (b₁ - b₂)
  have ha0 : (a₁ - a₂) * (a₁ - a₂) = 0 := by omega
  have hb0 : (b₁ - b₂) * (b₁ - b₂) = 0 := by omega
  have ha : a₁ - a₂ = 0 := by
    rcases Int.mul_eq_zero.mp ha0 with h | h <;> exact h
  have hb : b₁ - b₂ = 0 := by
    rcases Int.mul_eq_zero.mp hb0 with h | h <;> exact h
  constructor <;> omega

private theorem step_energy_le {S : Type} (F : FlowSystem S) (s : S) :
    F.energy (F.step s) ≤ F.energy s := by
  cases hs : F.isSpecial s
  · exact Nat.le_of_lt (F.energy_dec s hs)
  · rw [F.special_fixed s hs]
    exact Nat.le_refl _

private theorem energy_mono {S : Type} (F : FlowSystem S) :
    ∀ t : Nat, ∀ s : S, F.energy (flowAt F t s) ≤ F.energy s
  | 0, _ => Nat.le_refl _
  | t + 1, s =>
    Nat.le_trans (energy_mono F t (F.step s)) (step_energy_le F s)

private theorem flowAt_special {S : Type} (F : FlowSystem S) {s : S}
    (hs : F.isSpecial s = true) : ∀ k : Nat, flowAt F k s = s
  | 0 => rfl
  | k + 1 => by
    unfold flowAt
    rw [F.special_fixed s hs]
    exact flowAt_special F hs k

private theorem flowAt_add {S : Type} (F : FlowSystem S) :
    ∀ t k : Nat, ∀ s : S, flowAt F (t + k) s = flowAt F k (flowAt F t s)
  | 0, k, s => by
    simp [flowAt]
  | t + 1, k, s => by
    have : t + 1 + k = (t + k) + 1 := by omega
    rw [this]
    change flowAt F (t + k) (F.step s) = flowAt F k (flowAt F t (F.step s))
    exact flowAt_add F t k (F.step s)

private theorem exists_special_aux {S : Type} (F : FlowSystem S) :
    ∀ E : Nat, ∀ s : S, F.energy s ≤ E →
      ∃ T : Nat, T ≤ F.energy s ∧ F.isSpecial (flowAt F T s) = true
  | 0, s, hE => by
    cases hs : F.isSpecial s
    · have hlt := F.energy_dec s hs
      omega
    · exact ⟨0, Nat.zero_le _, hs⟩
  | E + 1, s, hE => by
    cases hs : F.isSpecial s
    · have hlt := F.energy_dec s hs
      have hle : F.energy (F.step s) ≤ E := by omega
      obtain ⟨T', hT'le, hT'sp⟩ := exists_special_aux F E (F.step s) hle
      refine ⟨T' + 1, ?_, ?_⟩
      · omega
      · exact hT'sp
    · exact ⟨0, Nat.zero_le _, hs⟩

private theorem inv_preserved {S : Type} (F : FlowSystem S) (P : S → Prop)
    (hPstep : ∀ x, P x → P (F.step x)) :
    ∀ t : Nat, ∀ s : S, P s → P (flowAt F t s)
  | 0, _, hs => hs
  | t + 1, s, hs => inv_preserved F P hPstep t (F.step s) (hPstep s hs)

end OMA.S_wpc_thomas_yau_conjecture

theorem OMA.solution : type_of% @OMA.S_wpc_thomas_yau_conjecture.main := by
  intro S F s P hP0 hPstep a₁ b₁ a₂ b₂ R
  refine ⟨OMA.S_wpc_thomas_yau_conjecture.phase_unique a₁ b₁ a₂ b₂ R, ?_, ?_, ?_⟩
  · intro t
    exact OMA.S_wpc_thomas_yau_conjecture.energy_mono F t s
  · obtain ⟨T, hTle, hTsp⟩ :=
      OMA.S_wpc_thomas_yau_conjecture.exists_special_aux F (F.energy s) s (Nat.le_refl _)
    refine ⟨T, hTle, hTsp, ?_⟩
    intro k
    rw [OMA.S_wpc_thomas_yau_conjecture.flowAt_add F T k s]
    exact OMA.S_wpc_thomas_yau_conjecture.flowAt_special F hTsp k
  · intro t
    exact OMA.S_wpc_thomas_yau_conjecture.inv_preserved F P hPstep t s hP0
