import OMAReductions.R_e_disk_graph_clique_R1

-- Credit: @iKzN
/-!
Use a rational point on the unit circle with the common denominator
cleared. When the x coordinates differ, orient toward the larger x.
A single evaluation of the separating quadratic then suffices.
-/

open OMA.S_e_disk_graph_clique

namespace DiskProjection

private lemma all_axes (x y s t : ℚ) (hs : 0 ≤ s) (h : x^2+y^2 ≤ s^2) :
    (1-t^2)*x + 2*t*y ≤ (1+t^2)*s := by
  have hp : 0 ≤ (1+t^2)*s := by positivity
  have key : ((1-t^2)*x + 2*t*y)^2 ≤ ((1+t^2)*s)^2 := by
    calc
      _ ≤ ((1-t^2)*x + 2*t*y)^2 + (2*t*x - (1-t^2)*y)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (1+t^2)^2 * (x^2+y^2) := by ring
      _ ≤ (1+t^2)^2 * s^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  exact le_of_sq_le_sq key hp

private lemma at_axis (x y s : ℚ) (hx : 0 < x) (hs : 0 ≤ s)
    (h : (1-(y/(s+x))^2)*x + 2*(y/(s+x))*y ≤ (1+(y/(s+x))^2)*s) :
    x^2 + y^2 ≤ s^2 := by
  have ha : 0 < s+x := by linarith
  have eq : x^2+y^2-s^2 =
      ((1-(y/(s+x))^2)*x + 2*(y/(s+x))*y - (1+(y/(s+x))^2)*s)*(s+x) := by
    field_simp
    ring
  apply sub_nonpos.mp
  rw [eq]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le

end DiskProjection

open DiskProjection

theorem OMA.solution : OMA.R_e_disk_graph_clique_R1.H1 := by
  unfold OMA.R_e_disk_graph_clique_R1.H1
  dsimp only
  intro d e hd he
  have hs : 0 ≤ d.r+e.r := add_nonneg hd he
  constructor
  · intro h t
    linarith only [all_axes (d.cx-e.cx) (d.cy-e.cy) _ t hs h]
  · split_ifs with h g
    · intro a b
      have hy : |d.cy-e.cy| ≤ d.r+e.r := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases h with eq|lt
      · rw [eq, sub_self]
        nlinarith [sq_abs (d.cy-e.cy), abs_nonneg (d.cy-e.cy)]
      · exact (lt.not_ge hy).elim
    · intro a _
      apply at_axis _ _ _ (sub_pos.mpr g) hs
      linarith only [a]
    · intro _ b
      have lt : d.cx < e.cx := lt_of_le_of_ne (le_of_not_gt g) (fun k => h (Or.inl k))
      have c := at_axis (e.cx-d.cx) (e.cy-d.cy) _ (sub_pos.mpr lt) hs (by linarith only [b])
      linarith only [c]
