import OMAStatements.S_mo_280787_c2

open OMA.S_mo_280787_c2

private theorem variation (M m₁ m₂ J : ℝ) {a X Y w : ℝ → ℝ}
    {s A B C D : ℝ} (ha : HasDerivAt a A s) (hx : HasDerivAt X B s)
    (hy : HasDerivAt Y C s) (hw : HasDerivAt w D s) :
    HasDerivAt (fun r => lagrangian M m₁ m₂ J (a r) (X r) (Y r) (w r))
      ((m₁ - m₂) * u (a s) (X s) (Y s) * v (a s) (X s) (Y s) * A +
       px M m₁ m₂ (a s) (X s) (Y s) * B + py M m₁ m₂ (a s) (X s) (Y s) * C +
       J * w s * D) s := by
  have hu := (hx.mul ha.cos).add (hy.mul ha.sin)
  have hv := (hy.mul ha.cos).sub (hx.mul ha.sin)
  have h := ((((((hx.pow 2).add (hy.pow 2)).const_mul M).add
    ((hu.pow 2).const_mul m₁)).add ((hv.pow 2).const_mul m₂)).add
    ((hw.pow 2).const_mul J)).div_const 2
  unfold lagrangian px py u v
  convert h using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_280787_c2.main := by
  intro M m₁ m₂ J x y a t Fx Fy τ X Y w P Q L spin U V moment hx hy _ha hw hP hQ
  have hs : spin = fun s => J * w s := by
    funext s
    exact (show HasDerivAt (L (a s) (X s) (Y s)) (J * w s) (w s) by
      simpa using variation M m₁ m₂ J (hasDerivAt_const (w s) (a s)) (hasDerivAt_const (w s) (X s))
        (hasDerivAt_const (w s) (Y s)) (hasDerivAt_id' (w s))).deriv
  have ds : HasDerivAt spin (J * deriv w t) t := by
    rw [hs]
    exact hw.hasDerivAt.const_mul J
  have da : HasDerivAt (fun b => L b (X t) (Y t) (w t)) moment (a t) := by
    simpa using variation M m₁ m₂ J (hasDerivAt_id' (a t)) (hasDerivAt_const (a t) (X t))
      (hasDerivAt_const (a t) (Y t)) (hasDerivAt_const (a t) (w t))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using variation M m₁ m₂ J (hasDerivAt_const (X t) (a t)) (hasDerivAt_id' (X t))
      (hasDerivAt_const (X t) (Y t)) (hasDerivAt_const (X t) (w t))
  · simpa using variation M m₁ m₂ J (hasDerivAt_const (Y t) (a t)) (hasDerivAt_const (Y t) (X t))
      (hasDerivAt_id' (Y t)) (hasDerivAt_const (Y t) (w t))
  · rw [ds.deriv, da.deriv, sub_eq_iff_eq_add]
  · have cross : deriv x t * Q t - deriv y t * P t = -moment := by
      dsimp [moment, U, V, P, Q, X, Y, px, py, u, v]
      ring
    have total := ((hx.hasDerivAt.mul hQ).sub (hy.hasDerivAt.mul hP)).add ds
    constructor
    · intro h
      linarith only [total.unique h, cross]
    · intro h
      convert total using 1 <;> try rfl
      linarith only [h, cross]
  · simp [moment, sub_ne_zero, and_assoc]
