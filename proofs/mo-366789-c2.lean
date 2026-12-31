import OMAStatements.S_mo_366789_c2

open OMA.S_mo_366789_c2 Filter Topology

namespace JetProof

private theorem form : GeneralKovalevskaya orders system := by
  refine ⟨by intro a; unfold orders; split <;> decide, 2,
    fun i => if i = 0 then 1 else 0, fun _ => 0,
    fun i _ => if i = 0 then 0 else 1, fun a z => z.2 a, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [orders]
  · intro a z
    exact ((ContinuousLinearMap.proj a : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × (Fin 1 → ℝ)) (Fin 2 → ℝ))).analyticAt z
  · intro p J
    rw [Fin.forall_fin_two]
    rfl

private theorem necessary (J : Jet) (h : realized J) : prolonged J := by
  obtain ⟨U,V,_,_,he,hu,hv⟩ := h
  have eq : Dt U =ᶠ[𝓝 J.base] V := he.mono fun _ hp => hp.1
  have ht : Tendsto (fun t : ℝ => (t, J.base.2)) (𝓝 J.base.1) (𝓝 J.base) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hx : Tendsto (fun x : ℝ => (J.base.1, x)) (𝓝 J.base.2) (𝓝 J.base) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  change (J.u.t = J.v.val ∧ J.v.tt = J.u.x) ∧ J.u.tt = J.v.t ∧ J.u.tx = J.v.x
  rw [← hu, ← hv]
  exact ⟨he.self_of_nhds, (eq.comp_tendsto ht).deriv_eq, (eq.comp_tendsto hx).deriv_eq⟩

noncomputable section

/- The eight free values are successive time derivatives of U at the base.
Since U_ttt = U_x, each spatial derivative shifts the index by three. -/
private def F0 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.u.val +
      J.v.val * (p.1 - J.base.1) +
      J.v.t * (p.1 - J.base.1)^2 / 2 +
      J.u.x * (p.1 - J.base.1)^3 / 6 +
      J.v.x * (p.1 - J.base.1)^4 / 24 +
      J.v.tx * (p.1 - J.base.1)^5 / 120 +
      J.u.xx * (p.1 - J.base.1)^6 / 720 +
      J.v.xx * (p.1 - J.base.1)^7 / 5040 +
    (p.2 - J.base.2) * (J.u.x +
      J.v.x * (p.1 - J.base.1) +
      J.v.tx * (p.1 - J.base.1)^2 / 2 +
      J.u.xx * (p.1 - J.base.1)^3 / 6 +
      J.v.xx * (p.1 - J.base.1)^4 / 24) +
    (p.2 - J.base.2)^2 / 2 * (J.u.xx +
      J.v.xx * (p.1 - J.base.1))

private def F1 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.v.val +
      J.v.t * (p.1 - J.base.1) +
      J.u.x * (p.1 - J.base.1)^2 / 2 +
      J.v.x * (p.1 - J.base.1)^3 / 6 +
      J.v.tx * (p.1 - J.base.1)^4 / 24 +
      J.u.xx * (p.1 - J.base.1)^5 / 120 +
      J.v.xx * (p.1 - J.base.1)^6 / 720 +
    (p.2 - J.base.2) * (J.v.x +
      J.v.tx * (p.1 - J.base.1) +
      J.u.xx * (p.1 - J.base.1)^2 / 2 +
      J.v.xx * (p.1 - J.base.1)^3 / 6) +
    (p.2 - J.base.2)^2 / 2 * (J.v.xx)

private def F2 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.v.t +
      J.u.x * (p.1 - J.base.1) +
      J.v.x * (p.1 - J.base.1)^2 / 2 +
      J.v.tx * (p.1 - J.base.1)^3 / 6 +
      J.u.xx * (p.1 - J.base.1)^4 / 24 +
      J.v.xx * (p.1 - J.base.1)^5 / 120 +
    (p.2 - J.base.2) * (J.v.tx +
      J.u.xx * (p.1 - J.base.1) +
      J.v.xx * (p.1 - J.base.1)^2 / 2)

private def F3 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.u.x +
      J.v.x * (p.1 - J.base.1) +
      J.v.tx * (p.1 - J.base.1)^2 / 2 +
      J.u.xx * (p.1 - J.base.1)^3 / 6 +
      J.v.xx * (p.1 - J.base.1)^4 / 24 +
    (p.2 - J.base.2) * (J.u.xx +
      J.v.xx * (p.1 - J.base.1))

private def F4 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.v.x +
      J.v.tx * (p.1 - J.base.1) +
      J.u.xx * (p.1 - J.base.1)^2 / 2 +
      J.v.xx * (p.1 - J.base.1)^3 / 6 +
    (p.2 - J.base.2) * (J.v.xx)

private def F5 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.v.tx +
      J.u.xx * (p.1 - J.base.1) +
      J.v.xx * (p.1 - J.base.1)^2 / 2

private def F6 (J : Jet) (p : ℝ × ℝ) : ℝ :=
  J.u.xx +
      J.v.xx * (p.1 - J.base.1)

private def F7 (J : Jet) (_p : ℝ × ℝ) : ℝ :=
  J.v.xx

set_option maxHeartbeats 2000000 in
private theorem Dt0 (J : Jet) : Dt (F0 J) = F1 J := by
  funext p
  simp (disch := fun_prop) [Dt, F0, F1, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]
  ring

set_option maxHeartbeats 2000000 in
private theorem Dt1 (J : Jet) : Dt (F1 J) = F2 J := by
  funext p
  simp (disch := fun_prop) [Dt, F1, F2, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]
  ring

set_option maxHeartbeats 2000000 in
private theorem Dt2 (J : Jet) : Dt (F2 J) = F3 J := by
  funext p
  simp (disch := fun_prop) [Dt, F2, F3, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]
  ring

set_option maxHeartbeats 2000000 in
private theorem Dx0 (J : Jet) : Dx (F0 J) = F3 J := by
  funext p
  simp (disch := fun_prop) [Dx, F0, F3, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]
  left
  ring

set_option maxHeartbeats 2000000 in
private theorem Dx1 (J : Jet) : Dx (F1 J) = F4 J := by
  funext p
  simp (disch := fun_prop) [Dx, F1, F4, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]
  left
  ring

set_option maxHeartbeats 2000000 in
private theorem Dx2 (J : Jet) : Dx (F2 J) = F5 J := by
  funext p
  simp (disch := fun_prop) [Dx, F2, F5, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]


set_option maxHeartbeats 2000000 in
private theorem Dx3 (J : Jet) : Dx (F3 J) = F6 J := by
  funext p
  simp (disch := fun_prop) [Dx, F3, F6, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]


set_option maxHeartbeats 2000000 in
private theorem Dx4 (J : Jet) : Dx (F4 J) = F7 J := by
  funext p
  simp (disch := fun_prop) [Dx, F4, F7, deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub]


private theorem afst (p : ℝ × ℝ) : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) p :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p

private theorem asnd (p : ℝ × ℝ) : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) p :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p

set_option maxHeartbeats 2000000 in
private theorem analytic0 (J : Jet) : AnalyticAt ℝ (F0 J) J.base := by
  unfold F0
  have h₁ := afst J.base
  have h₂ := asnd J.base
  fun_prop

set_option maxHeartbeats 2000000 in
private theorem analytic1 (J : Jet) : AnalyticAt ℝ (F1 J) J.base := by
  unfold F1
  have h₁ := afst J.base
  have h₂ := asnd J.base
  fun_prop

private theorem sufficient (J : Jet) (h : prolonged J) : realized J := by
  obtain ⟨⟨ht,hv⟩,htt,htx⟩ :
      (J.u.t = J.v.val ∧ J.v.tt = J.u.x) ∧ J.u.tt = J.v.t ∧ J.u.tx = J.v.x := h
  refine ⟨F0 J, F1 J, analytic0 J, analytic1 J, ?_, ?_, ?_⟩
  · simp only [Dt0, Dt1, Dt2, Dx0]
    exact Eventually.of_forall fun _ => ⟨trivial,trivial⟩
  · unfold jetAt
    rw [Dt0, Dt1, Dx0, Dx1, Dx3]
    simp [F0, F1, F2, F3, F4, F6, ← ht, ← htt, ← htx]
  · unfold jetAt
    rw [Dt1, Dt2, Dx1, Dx2, Dx4]
    simp [F1, F2, F3, F4, F5, F7, ← hv]

end

private theorem strict : {J | realized J} ⊂ {J | raw J} := by
  refine ⟨fun J h => (necessary J h).1, ?_⟩
  intro sub
  let J : Jet := ⟨(0,0), ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,0⟩⟩
  have h : realized J := sub (show raw J from ⟨rfl,rfl⟩)
  exact one_ne_zero (α := ℝ) (necessary J h).2.2

end JetProof

open JetProof in
theorem OMA.solution : type_of% @OMA.S_mo_366789_c2.main := by
  exact ⟨form, Set.ext fun J => ⟨necessary J, sufficient J⟩, strict⟩
