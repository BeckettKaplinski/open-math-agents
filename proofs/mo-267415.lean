import OMAStatements.S_mo_267415

-- Coordinate rules for the three algebras; every algebraic clause is then one simp + grind, and the hand part is only the witnesses.
open OMA.S_mo_267415 Function

abbrev B := @BidoubleCover
abbrev O := @OddPart

variable {R : Type*} [CommRing R] {x y z : R} (c d : QuadExt R x) (a b : B R x y z) (u v : O R x y z) (r : R)

@[simp] lemma qe : c = d ↔ c.re = d.re ∧ c.im = d.im := by cases c; cases d; simp
@[simp] lemma qa : c + d = ⟨c.re + d.re, c.im + d.im⟩ := rfl
@[simp] lemma qm : c * d = ⟨c.re * d.re + x * c.im * d.im, c.re * d.im + c.im * d.re⟩ := rfl
@[simp] lemma qn : -c = ⟨-c.re, -c.im⟩ := rfl
@[simp] lemma ca : algebraMap R (CubeCover R x y z) r = mkCube r 0 0 0 0 0 0 0 := rfl
@[simp] lemma cs (a : CubeCover R x y z) : r • a = mkCube (r * a.re.re.re) (r * a.re.re.im) (r * a.re.im.re) (r * a.im.re.re) (r * a.im.im.re) (r * a.im.re.im) (r * a.re.im.im) (r * a.im.im.im) := rfl
@[simp] lemma be : a = b ↔ a.a0 = b.a0 ∧ a.a1 = b.a1 ∧ a.a2 = b.a2 ∧ a.a3 = b.a3 := by cases a; cases b; simp
@[simp] lemma ba : a + b = ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3⟩ := rfl
@[simp] lemma bm : a * b =
    ⟨a.a0 * b.a0 + y * z * a.a1 * b.a1 + z * x * a.a2 * b.a2 + x * y * a.a3 * b.a3,
      a.a0 * b.a1 + a.a1 * b.a0 + x * (a.a2 * b.a3 + a.a3 * b.a2),
      a.a0 * b.a2 + a.a2 * b.a0 + y * (a.a3 * b.a1 + a.a1 * b.a3),
      a.a0 * b.a3 + a.a3 * b.a0 + z * (a.a1 * b.a2 + a.a2 * b.a1)⟩ := rfl
@[simp] lemma bo : (1 : B R x y z) = ⟨1, 0, 0, 0⟩ := rfl
@[simp] lemma bs : r • a = ⟨r * a.a0, r * a.a1, r * a.a2, r * a.a3⟩ := rfl
@[simp] lemma br : algebraMap R (B R x y z) r = ⟨r, 0, 0, 0⟩ := rfl
@[simp] lemma oe : u = v ↔ u.u0 = v.u0 ∧ u.u1 = v.u1 ∧ u.u2 = v.u2 ∧ u.u3 = v.u3 := by cases u; cases v; simp
@[simp] lemma oa : u + v = ⟨u.u0 + v.u0, u.u1 + v.u1, u.u2 + v.u2, u.u3 + v.u3⟩ := rfl
@[simp] lemma oq : -u = ⟨-u.u0, -u.u1, -u.u2, -u.u3⟩ := rfl
@[simp] lemma os : a • u =
    ⟨a.a0 * u.u0 + a.a1 * u.u1 + a.a2 * u.u2 + a.a3 * u.u3,
      a.a0 * u.u1 + y * z * a.a1 * u.u0 + z * a.a2 * u.u3 + y * a.a3 * u.u2,
      a.a0 * u.u2 + z * x * a.a2 * u.u0 + x * a.a3 * u.u1 + z * a.a1 * u.u3,
      a.a0 * u.u3 + x * y * a.a3 * u.u0 + y * a.a1 * u.u2 + x * a.a2 * u.u1⟩ := rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_267415.main := by
  intro R _ x y z
  simp only [isUnit_iff_exists_inv]
  let P (u : O R x y z) (a : B R x y z) := coeff123 (oddToCube u * toCube a)
  have n (t a : R) (h : 2 * t = 1) (k : -a = a) : a = 0 := by
    rw [← one_mul a, ← h, mul_comm 2, mul_assoc, two_mul, add_eq_zero_iff_neg_eq.2 k, mul_zero]
  have ⟨Φ, F⟩ : ∃ Φ : O R x y z ≃ₗ[B R x y z] DualModule R x y z, ∀ u a, Φ u a = P u a := by
    refine ⟨{
      toFun u := { toFun := P u, map_add' := ?_, map_smul' := ?_ }
      map_add' u v := LinearMap.ext fun a => (?_ : P _ a = P u a + P v a)
      map_smul' b u := LinearMap.ext fun a => (?_ : P _ a = P u (b * a))
      invFun f := ⟨f 1, f (w₁ R x y z), f (w₂ R x y z), f (w₃ R x y z)⟩
      left_inv := ?_
      right_inv f := LinearMap.ext fun a => (by
        have k a b : f (a • b) = a * f b := f.map_smul' a b
        rw [show a = a.a0 • 1 + a.a1 • w₁ R x y z + a.a2 • w₂ R x y z + a.a3 • w₃ R x y z by simp [w₁, w₂, w₃]]
        simp only [f.map_add', k]
        simp [P, w₁, w₂, w₃, coeff123, oddToCube, toCube, mkCube]
        grind : _ = f a) }, fun _ _ => rfl⟩ <;> simp [LeftInverse, P, w₁, w₂, w₃, mkCube, toCube, oddToCube, coeff123] <;> grind
  refine ⟨⟨?_, ?_, ?_, ⟨⟨σ₁, σ₁, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨σ₂, σ₂, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨σ₃, σ₃, ?_, ?_⟩, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, (?_ : σ₁ _ = _ ∧ σ₁ _ = _ ∧ σ₁ _ = _ ∧ σ₂ _ = _ ∧ σ₂ _ = _ ∧ σ₂ _ = _ ∧ σ₃ _ = _ ∧ σ₃ _ = _ ∧ σ₃ _ = _)⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ⟨t, h⟩ => ⟨fun a => ⟨fun e => ⟨⟨a.re.re.re, a.im.im.re, a.im.re.im, a.re.im.im⟩, ?_⟩, ?_⟩, fun a => ⟨fun e => ⟨⟨a.im.im.im, a.re.re.im, a.re.im.re, a.im.re.re⟩, ?_⟩, ?_⟩⟩⟩,
    Φ, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ⟨t, _⟩ ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ⟨d, e, f, g⟩ => ⟨⟨t * t * d, t * t * b * c * e, t * t * c * a * f, t * t * a * b * g⟩, ?_, fun v ⟨w, _⟩ => by
      simp [y₁, y₂, y₃, mkCube, toCube, oddToCube] at w ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := w
      grind⟩⟩
  all_goals simp [F, P, τ, galoisTrace, LeftInverse, RightInverse, Injective, σ₁, σ₂, σ₃, y₁, y₂, y₃, w₁, w₂, w₃, mkCube, toCube, oddToCube, coeff123, oddσ₁, oddσ₂, oddσ₃, barσ₁, barσ₂, barσ₃] at * <;> grind
