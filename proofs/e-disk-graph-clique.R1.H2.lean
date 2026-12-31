import OMAReductions.R_e_disk_graph_clique_R1

-- Credit: @iKzN
/-!
Four ordered samples of a quadratic have zero third divided difference.
An alternating weak sign pattern therefore forces equality. Resolve all
ties by a fixed order on indices, also for repeated quadratics.
-/

open Finset

namespace QuadraticEnvelope

private lemma ties (A B C a b c d : ℚ)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (ha : 0 ≤ A*a^2 + B*a + C) (hb : A*b^2 + B*b + C ≤ 0)
    (hc : 0 ≤ A*c^2 + B*c + C) (hd : A*d^2 + B*d + C ≤ 0) :
    A*a^2 + B*a + C = 0 ∧ A*b^2 + B*b + C = 0 := by
  let P := fun t => A*t^2 + B*t + C
  have eq : (c-b)*(d-b)*(d-c)*P a + (c-a)*(d-a)*(d-c)*(-P b) +
      (b-a)*(d-a)*(d-b)*P c + (b-a)*(c-a)*(c-b)*(-P d) = 0 := by
    unfold P
    ring
  have h₁ : 0 < (c-b)*(d-b)*(d-c) :=
    mul_pos (mul_pos (sub_pos.mpr bc) (sub_pos.mpr (bc.trans cd))) (sub_pos.mpr cd)
  have h₂ : 0 < (c-a)*(d-a)*(d-c) :=
    mul_pos (mul_pos (sub_pos.mpr (ab.trans bc))
      (sub_pos.mpr (ab.trans (bc.trans cd)))) (sub_pos.mpr cd)
  have h₃ : 0 < (b-a)*(d-a)*(d-b) :=
    mul_pos (mul_pos (sub_pos.mpr ab)
      (sub_pos.mpr (ab.trans (bc.trans cd)))) (sub_pos.mpr (bc.trans cd))
  have h₄ : 0 < (b-a)*(c-a)*(c-b) :=
    mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))) (sub_pos.mpr bc)
  have s₁ := mul_nonneg h₁.le (show 0 ≤ P a from ha)
  have s₂ := mul_nonneg h₂.le (neg_nonneg.mpr (show P b ≤ 0 from hb))
  have s₃ := mul_nonneg h₃.le (show 0 ≤ P c from hc)
  have s₄ := mul_nonneg h₄.le (neg_nonneg.mpr (show P d ≤ 0 from hd))
  have za : (c-b)*(d-b)*(d-c)*P a = 0 := by linarith only [s₁,s₂,s₃,s₄,eq]
  have zb : (c-a)*(d-a)*(d-c)*(-P b) = 0 := by linarith only [s₁,s₂,s₃,s₄,eq]
  exact ⟨(mul_eq_zero.mp za).resolve_left h₁.ne',
    neg_eq_zero.mp ((mul_eq_zero.mp zb).resolve_left h₂.ne')⟩

end QuadraticEnvelope

open QuadraticEnvelope

theorem OMA.solution : OMA.R_e_disk_graph_clique_R1.H2 := by
  intro n A B C s hs
  let Q := fun i t => A i*t^2 + B i*t + C i
  have chooseMax (t : ℚ) : ∃ j ∈ s, (∀ i ∈ s, Q i t ≤ Q j t) ∧
      ∀ i ∈ s, Q i t = Q j t → j ≤ i := by
    obtain ⟨k,hk,hmax⟩ := exists_max_image s (fun i => Q i t) hs
    let best := s.filter (fun i => Q i t = Q k t)
    have nonempty : best.Nonempty := ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image best id nonempty
    obtain ⟨hjs,ej⟩ := mem_filter.mp hj
    exact ⟨j,hjs,fun i hi => (hmax i hi).trans_eq ej.symm,
      fun i hi e => hmin i (mem_filter.mpr ⟨hi,e.trans ej⟩)⟩
  choose f memF maxF minF using chooseMax
  refine ⟨f, fun t => ⟨memF t,maxF t⟩, ?_⟩
  intro a b c d ab bc cd ac bd
  have h₁ : Q (f b) a ≤ Q (f a) a := maxF a _ (memF b)
  have h₂ : Q (f a) b ≤ Q (f b) b := maxF b _ (memF a)
  have h₃ : Q (f b) c ≤ Q (f a) c := by rw [ac]; exact maxF c _ (memF b)
  have h₄ : Q (f a) d ≤ Q (f b) d := by rw [bd]; exact maxF d _ (memF a)
  unfold Q at h₁ h₂ h₃ h₄
  obtain ⟨za,zb⟩ := ties (A (f a)-A (f b)) (B (f a)-B (f b)) (C (f a)-C (f b))
    a b c d ab bc cd (by linarith only [h₁]) (by linarith only [h₂])
    (by linarith only [h₃]) (by linarith only [h₄])
  exact le_antisymm (minF a _ (memF b) (by unfold Q; linarith only [za]))
    (minF b _ (memF a) (by unfold Q; linarith only [zb]))
