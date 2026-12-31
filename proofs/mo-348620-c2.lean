import OMAStatements.S_mo_348620_c2

open OMA.S_mo_348620_c2 Set Filter
open scoped Topology

noncomputable section
namespace Dixon

def q (a x y : ℝ) := (x^2 - x*y + y^2 - a*(x+y) + a^2)/3
def rad (a t : ℝ) := 4*t^3 - a*(a^3-8)/12*t - (8-20*a^3-a^6)/216

lemma positive (a x y : ℝ) (h : x < y) : 0 < (y-x)*q a x y := by
  apply mul_pos (sub_pos.mpr h)
  rw [show q a x y = (3*(y-x)^2 + (x+y-2*a)^2)/12 by unfold q; ring]
  have := sub_pos.mpr h
  positivity

lemma root (a x y : ℝ) (h : x^3+y^3-3*a*x*y = 1) (hs : x < y) :
    Real.sqrt (rad a (coord a x y)) = (y-x)*q a x y := by
  have he : rad a (coord a x y) - ((y-x)*q a x y)^2 =
      (x^3+y^3-3*a*x*y-1)*(3*q a x y*(x+y-5*a)+(1+a^3))/27 := by
    unfold rad coord q
    ring
  rw [h, sub_self, zero_mul, zero_div] at he
  rw [sub_eq_zero.mp he, Real.sqrt_sq (positive a x y hs).le]

lemma derivCoord (a x : ℝ) (y : ℝ → ℝ) (hy : DifferentiableAt ℝ y x)
    (hc : ∀ᶠ t in 𝓝 x, t^3 + (y t)^3 - 3*a*t*y t = 1)
    (hd : (y x)^2 - a*x ≠ 0) :
    HasDerivAt (fun t => coord a t (y t)) (-((y x-x)*q a x (y x)) / ((y x)^2-a*x)) x := by
  have X := hasDerivAt_id' x
  have Y := hy.hasDerivAt
  have H := ((X.pow 3).add (Y.pow 3)).sub ((X.const_mul (3*a)).mul Y)
  have hz := H.unique ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hc)
  have K := ((((((X.pow 2).sub (X.mul Y)).add (Y.pow 2)).sub
    ((X.add Y).const_mul a)).add_const (a^2)).div_const 3).sub_const (a^2/4)
  convert K using 1 <;> try rfl
  unfold q
  apply (div_eq_iff hd).mpr
  linear_combination (x+a-2*y x) / 9 * hz

end Dixon

open Dixon

theorem OMA.solution : type_of% @OMA.S_mo_348620_c2.main := by
  intro a z y h0 hy hc hd hs
  let f := fun t => coord a t (y t)
  let d := fun t => -((y t-t)*q a t (y t)) / ((y t)^2-a*t)
  let g := fun t => 1 / Real.sqrt (rad a t)
  have H : ∀ x ∈ uIcc 0 z, HasDerivAt f (d x) x :=
    fun x hx => derivCoord a x y (hy x hx) (hc x hx) (hd x hx)
  have D : ContinuousOn d (uIcc 0 z) := by
    have cy : ContinuousOn y (uIcc 0 z) := fun x hx => (hy x hx).continuousAt.continuousWithinAt
    unfold d q
    apply ContinuousOn.div _ _ hd <;> fun_prop
  have R : ∀ x ∈ uIcc 0 z, Real.sqrt (rad a (f x)) = (y x-x)*q a x (y x) :=
    fun x hx => root a x (y x) (hc x hx).self_of_nhds (hs x hx)
  have G : ContinuousOn g (f '' uIcc 0 z) := by
    apply continuousOn_const.div
    · unfold rad
      fun_prop
    · rintro _ ⟨x,hx,rfl⟩
      rw [R x hx]
      exact (positive a x (y x) (hs x hx)).ne'
  have E : f 0 = (a-2)^2/12 := by
    unfold f coord
    rw [h0]
    ring
  change _ = ∫ t in f z..(a-2)^2/12, g t
  rw [← E, intervalIntegral.integral_symm (f 0) (f z), ← intervalIntegral.integral_comp_mul_deriv' H D G,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  change 1 / ((y x)^2-a*x) = -(1 / Real.sqrt (rad a (f x)) * d x)
  rw [R x hx]
  have hp := (positive a x (y x) (hs x hx)).ne'
  unfold d
  rw [neg_div, mul_neg, neg_neg, ← mul_div_assoc, div_mul_cancel₀ _ hp]
