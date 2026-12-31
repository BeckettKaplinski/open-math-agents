import OMAStatements.S_mo_392234_c2

open OMA.S_mo_392234_c2

noncomputable section

namespace CuspProduct

private lemma cubic_affine (a : ℂ) : cubic (affine a) := by
  simp [cubic, affine]

private lemma affine_ne_zero (a : ℂ) : affine a ≠ 0 := by
  intro h
  simpa [affine] using congrFun h 1

private lemma recover {p : Triple} (hp : cubic p) (hy : p 1 ≠ 0) :
    ∀ i, p i = p 1 * affine (p 0 / p 1) i := by
  unfold cubic at hp
  intro i
  fin_cases i <;> simp [affine]
  all_goals field_simp
  all_goals linear_combination -hp

private lemma affine_iff {p : Triple} (hp : cubic p) (a : ℂ) :
    proportional p (affine a) ↔ p 1 ≠ 0 ∧ p 0 / p 1 = a := by
  constructor
  · rintro ⟨k, hk, h⟩
    have h0 : p 0 = k * a := h 0
    have h1 : p 1 = k := by simpa [affine] using h 1
    rw [h0, h1]
    exact ⟨hk, by field_simp⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨p 1, hy, recover hp hy⟩

/- 每个双锥点的两个三元组都能用同一个多项式映射参数化，允许零向量。 -/
private def parametrise {R : Type} [CommRing R] (u : Fin 3 → R) : Fin 3 → R :=
  ![u 0 * (u 1 * u 2 ^ 2), u 0 * u 2 ^ 3, u 0 * u 1 ^ 3]

private lemma parametrise_cubic (u : Triple) : cubic (parametrise u) := by
  simp [cubic, parametrise]
  ring

private lemma parametrise_onto {p : Triple} (hp : cubic p) :
    ∃ u : Triple, parametrise u = p := by
  by_cases hy : p 1 = 0
  · have hx : p 0 = 0 := by
      apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
      simpa [cubic, hy] using hp
    refine ⟨![p 2, 1, 0], ?_⟩
    funext i
    fin_cases i <;> simp [parametrise, hx, hy]
  · refine ⟨![p 1, p 0 / p 1, 1], ?_⟩
    funext i
    exact (show parametrise ![p 1, p 0 / p 1, 1] i = p 1 * affine (p 0 / p 1) i by
      fin_cases i <;> simp [parametrise, affine]).trans (recover hp hy i).symm

section
open MvPolynomial

private abbrev Index := Fin 3 ⊕ Fin 3
private abbrev Poly := MvPolynomial Index ℂ

private def substitute : Index → Poly :=
  Sum.elim (parametrise (fun i => X (Sum.inl i)))
    (parametrise (fun i => X (Sum.inr i)))

private def coordinates (u v : Triple) : Index → ℂ :=
  Sum.elim (parametrise u) (parametrise v)

private lemma eval_substitute (u v : Triple) (i : Index) :
    eval (Sum.elim u v) (substitute i) = coordinates u v i := by
  rcases i with i | i <;> fin_cases i <;>
    simp [coordinates, substitute, parametrise]

private lemma eval_pull (u v : Triple) (f : Poly) :
    eval (Sum.elim u v) (bind₁ substitute f) = eval (coordinates u v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, eval_substitute]

private lemma vanishes_iff (f : Poly) : vanishes f ↔ bind₁ substitute f = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    let u := fun i => x (Sum.inl i)
    let v := fun i => x (Sum.inr i)
    have he : x = Sum.elim u v := by
      funext i
      cases i <;> rfl
    rw [he, eval_pull, map_zero]
    exact h (parametrise u, parametrise v) ⟨parametrise_cubic u, parametrise_cubic v⟩
  · intro h p hp
    obtain ⟨u, hu⟩ := parametrise_onto hp.1
    obtain ⟨v, hv⟩ := parametrise_onto hp.2
    rw [← hu, ← hv]
    change eval (coordinates u v) f = 0
    rw [← eval_pull, h, map_zero]

private lemma irreducible_product : irreducibleCone := by
  intro f g
  rw [vanishes_iff, vanishes_iff, vanishes_iff, map_mul, mul_eq_zero]
  exact id
end

open Polynomial

/- 在尖点处，对多项式恒等式 X³ = Y²Z 求二阶和三阶导数。 -/
private lemma cusp_derivatives {x y r : ℂ[X]} {z : ℂ}
    (h : x ^ 3 = y ^ 2 * r) (hx : x.eval z = 0) (hy : y.eval z = 0)
    (hr : r.eval z ≠ 0) :
    (derivative x).eval z = 0 ∧ (derivative y).eval z = 0 := by
  rw [pow_succ, sq, sq] at h
  have h2 := congrArg (fun p : ℂ[X] => derivative (derivative p)) h
  have h3 := congrArg (fun p : ℂ[X] => (derivative p).eval z) h2
  have h2' := congrArg (fun p : ℂ[X] => p.eval z) h2
  simp only [derivative_mul, map_add, eval_add, eval_mul, hx, hy, zero_mul, mul_zero,
    zero_add, add_zero] at h2'
  have dy : (derivative y).eval z = 0 := by
    have he : 2 * (derivative y).eval z ^ 2 * r.eval z = 0 := by
      linear_combination -h2'
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hr)).resolve_left (by norm_num))
  simp only [derivative_mul, map_add, eval_add, eval_mul, hx, hy, dy, zero_mul, mul_zero,
    zero_add, add_zero] at h3
  have he : 6 * (derivative x).eval z ^ 3 = 0 := by linear_combination h3
  exact ⟨(pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    ((mul_eq_zero.mp he).resolve_left (by norm_num)), dy⟩

private def cusp : Triple := ![0, 0, 1]

private lemma stationary {f : Forms} (hf : ∀ t, cubic (value f t)) (z : ℂ)
    (hs : proportional cusp (value f z)) : ¬ moves f z := by
  obtain ⟨k, hk, he⟩ := hs
  have hx : (f 0).eval z = 0 := (mul_eq_zero.mp (he 0).symm).resolve_left hk
  have hy : (f 1).eval z = 0 := (mul_eq_zero.mp (he 1).symm).resolve_left hk
  have hr : (f 2).eval z ≠ 0 := by
    intro hr
    have h : (1 : ℂ) = k * (f 2).eval z := he 2
    simp [hr] at h
  have eq : f 0 ^ 3 = f 1 ^ 2 * f 2 := by
    apply Polynomial.funext
    intro t
    rw [eval_pow, eval_mul, eval_pow]
    exact hf t
  obtain ⟨dx, dy⟩ := cusp_derivatives eq hx hy hr
  rintro ⟨i, j, hij⟩
  apply hij
  fin_cases i <;> fin_cases j <;> simp [hx, hy, dx, dy]

private lemma avoids_pair {f : Patch} (hf : embeddedPatch f) (z : ℂ) :
    ¬ same (cusp, cusp) (point f z) := by
  rintro ⟨h₁, h₂⟩
  rcases hf.2.1 z with hm | hm
  · exact stationary (f := f.1) (fun t => (hf.1 t).1.1) z h₁ hm
  · exact stationary (f := f.2) (fun t => (hf.1 t).1.2) z h₂ hm

private lemma proper_locus : locus ⊂ surface := by
  refine ⟨fun _ h => h.1, ?_⟩
  have hc : cubic cusp := by simp [cubic, cusp]
  have hn : cusp ≠ 0 := by
    intro h
    simpa [cusp] using congrFun h 2
  intro hs
  obtain ⟨_, f, g, hfg, z, hz⟩ := hs (show (cusp, cusp) ∈ surface from ⟨⟨hc, hc⟩, hn, hn⟩)
  exact hz.elim (avoids_pair hfg.1 z) (avoids_pair hfg.2.1 z)

/- 令两因子的正规化参数为 a + z 与 b + 1/z。两个分量在不同点到达尖点，
   所以每个源坐标图上总有一个分量给出正则逆坐标。 -/
private def direct (a : ℂ) : Forms := ![C a + X, 1, (C a + X) ^ 3]

private def reciprocal (b : ℂ) : Forms :=
  ![(1 + C b * X) * X ^ 2, X ^ 3, (1 + C b * X) ^ 3]

private def reversePoint (b z : ℂ) : Triple :=
  ![(1 + b * z) * z ^ 2, z ^ 3, (1 + b * z) ^ 3]

private lemma direct_value (a z : ℂ) : value (direct a) z = affine (a + z) := by
  funext i
  fin_cases i <;> simp [value, direct, affine]

private lemma reciprocal_value (a z : ℂ) :
    value (reciprocal a) z = reversePoint a z := by
  funext i
  fin_cases i <;> simp [value, reciprocal, reversePoint]

private lemma reverse_cubic (a z : ℂ) : cubic (reversePoint a z) := by
  simp [cubic, reversePoint]
  ring

private lemma reverse_ne_zero (a z : ℂ) : reversePoint a z ≠ 0 := by
  intro h
  have hz : z = 0 := by simpa [reversePoint] using congrFun h 1
  simpa [reversePoint, hz] using congrFun h 2

private lemma direct_moves (a z : ℂ) : moves (direct a) z := by
  refine ⟨0, 1, ?_⟩
  simp [direct]

private lemma direct_inj {a z w : ℂ}
    (h : proportional (value (direct a) z) (value (direct a) w)) : z = w := by
  rw [direct_value, direct_value, affine_iff (cubic_affine _)] at h
  simpa [affine] using h.2

private lemma flip_prop {p q : Triple} (h : proportional p q) : proportional q p := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k⁻¹, inv_ne_zero hk, fun i => by rw [he, inv_mul_cancel_left₀ hk]⟩

private lemma overlap (a z w : ℂ) :
    proportional (value (direct a) z) (value (reciprocal a) w) ↔ z * w = 1 := by
  rw [direct_value, reciprocal_value]
  have hs : proportional (affine (a + z)) (reversePoint a w) ↔
      proportional (reversePoint a w) (affine (a + z)) := ⟨flip_prop, flip_prop⟩
  rw [hs, affine_iff (reverse_cubic _ _)]
  simp only [reversePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hw, he⟩
    have hw' : w ≠ 0 := by
      intro hw0
      simp [hw0] at hw
    rw [div_eq_iff hw] at he
    apply mul_right_cancel₀ (pow_ne_zero 2 hw')
    linear_combination -he
  · intro he
    have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one he
    refine ⟨pow_ne_zero 3 hw, (div_eq_iff (pow_ne_zero 3 hw)).mpr ?_⟩
    linear_combination -w ^ 2 * he

private lemma graph (a b : ℂ) :
    embedsLine (direct a, reciprocal b) (reciprocal a, direct b) := by
  refine ⟨⟨?_, fun z => Or.inl (direct_moves a z), ?_⟩,
    ⟨?_, fun z => Or.inr (direct_moves b z), ?_⟩, ?_⟩
  · intro z
    change (value (direct a) z, value (reciprocal b) z) ∈ surface
    rw [direct_value, reciprocal_value]
    exact ⟨⟨cubic_affine _, reverse_cubic _ _⟩, affine_ne_zero _, reverse_ne_zero _ _⟩
  · exact fun _ _ h => direct_inj (a := a) h.1
  · intro z
    change (value (reciprocal a) z, value (direct b) z) ∈ surface
    rw [direct_value, reciprocal_value]
    exact ⟨⟨reverse_cubic _ _, cubic_affine _⟩, reverse_ne_zero _ _, affine_ne_zero _⟩
  · exact fun _ _ h => direct_inj (a := b) h.2
  · intro z w
    constructor
    · exact fun h => (overlap a z w).mp h.1
    · intro he
      exact ⟨(overlap a z w).mpr he, flip_prop ((overlap b w z).mpr ((mul_comm w z).trans he))⟩

private lemma covered (a b : ℂ) : chart a b ∈ locus := by
  refine ⟨⟨⟨cubic_affine a, cubic_affine b⟩, affine_ne_zero a, affine_ne_zero b⟩,
    _, _, graph (a - 1) (b - 1), 1, Or.inl ?_⟩
  change proportional (affine a) (value (direct (a - 1)) 1) ∧
    proportional (affine b) (value (reciprocal (b - 1)) 1)
  rw [direct_value, reciprocal_value, sub_add_cancel]
  constructor
  · exact ⟨1, one_ne_zero, fun i => (one_mul _).symm⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    intro i
    fin_cases i <;> simp [affine, reversePoint]

end CuspProduct

open CuspProduct

theorem OMA.solution : type_of% @OMA.S_mo_392234_c2.main := by
  refine ⟨irreducible_product, ?_, fun a b _ => covered a b, proper_locus⟩
  intro p hp a b
  change proportional p.1 (affine a) ∧ proportional p.2 (affine b) ↔ _
  rw [affine_iff hp.1.1, affine_iff hp.1.2]
  tauto

end
