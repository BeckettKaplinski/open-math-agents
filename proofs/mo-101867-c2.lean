import OMAStatements.S_mo_101867_c2

open Filter Topology OMA.S_mo_101867_c2

namespace OMA.S_mo_101867_c2

variable {d : ℕ} {Ω : Set (X d)} {L : Jet d → ℝ} {r : X d → Y d}

private theorem squareDerivative (hL : Differentiable ℝ L) (z v : Jet d) :
    fderiv ℝ (fun w => L w ^ 2) z v = 2 * L z * fderiv ℝ L z v := by
  simp only [pow_two]
  change fderiv ℝ (L * L) z v = _
  rw [((hL z).hasFDerivAt.mul (hL z).hasFDerivAt).fderiv]
  simp
  ring

private theorem productRule (hL : Differentiable ℝ L) (hr : Regular Ω L r)
    (a : Fin (d + 1)) {x : X d} (hx : x ∈ Ω) :
    EL (fun z => L z ^ 2) r a x =
      2 * density L r x * EL L r a x -
      2 * ∑ i, momentum L r a i x * fderiv ℝ (density L r) x (Pi.single i 1) := by
  have hp (i : Fin d) : momentum (fun z => L z ^ 2) r a i =
      fun y => 2 * density L r y * momentum L r a i y := by
    funext y
    exact squareDerivative hL _ _
  have hd (i : Fin d) (v : X d) :
      fderiv ℝ (momentum (fun z => L z ^ 2) r a i) x v =
      2 * density L r x * fderiv ℝ (momentum L r a i) x v +
      2 * (momentum L r a i x * fderiv ℝ (density L r) x v) := by
    rw [hp]
    have h := ((hr.1 x hx).2.1.hasFDerivAt.const_mul (2 : ℝ)).mul
      ((hr.1 x hx).2.2 a i).hasFDerivAt
    have he := congrArg (fun D : X d →L[ℝ] ℝ => D v) h.fderiv
    refine he.trans ?_
    simp
    ring
  unfold EL
  simp only [squareDerivative hL, hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold density
  ring

private theorem cancelDensity (ho : IsOpen Ω) (hn : ∀ z, 0 ≤ L z)
    (hr : Regular Ω L r)
    (h : ∀ x ∈ Ω, ∀ a, density L r x * EL L r a x = 0) :
    Extremal Ω L r := by
  intro x hx a
  by_contra ha
  have hzero : ∀ᶠ y in 𝓝 x, fderiv ℝ L (jet r y) = 0 := by
    filter_upwards [ho.mem_nhds hx,
      ((hr.2 a).continuousAt (ho.mem_nhds hx)).eventually_ne ha] with y hy hne
    have hz : L (jet r y) = 0 := (mul_eq_zero.mp (h y hy a)).resolve_right hne
    have hm : IsLocalMin L (jet r y) :=
      Eventually.of_forall fun z => hz.le.trans (hn z)
    exact hm.fderiv_eq_zero
  have hp (i : Fin d) : fderiv ℝ (momentum L r a i) x = 0 := by
    have he : momentum L r a i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hzero] with y hy
      simp [momentum, hy]
    rw [he.fderiv_eq, fderiv_const_apply]
  apply ha
  simp [EL, hzero.self_of_nhds, hp]

end OMA.S_mo_101867_c2

theorem OMA.solution : type_of% @OMA.S_mo_101867_c2.main := by
  intro d Ω ho L hn hL C hC
  constructor
  · intro he r hr heither x hx a
    have hb := (he r hr).mp
    have h₁ := heither.elim id (he r hr).mpr
    have h := productRule hL (hC r hr) a hx
    rw [hb h₁ x hx a, h₁ x hx a, mul_zero, zero_sub] at h
    linarith
  · intro test r hr
    constructor
    · intro h x hx a
      rw [productRule hL (hC r hr) a hx, h x hx a, test r hr (.inl h) x hx a]
      ring
    · intro h
      apply cancelDensity ho hn (hC r hr)
      intro x hx a
      have e := productRule hL (hC r hr) a hx
      rw [h x hx a, test r hr (.inr h) x hx a, mul_zero, sub_zero, mul_assoc] at e
      linarith

