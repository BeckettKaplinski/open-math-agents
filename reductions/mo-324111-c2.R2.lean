import OMAStatements.S_mo_324111_c2

-- Reduction mo-324111-c2.R2 of Is there a non-Kac complex finite dimensional semisimple Hopf algebra?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
A criterion using the order-three integral tensor D = (id ⊗ Δ)Δt.
The commutative case and the case spanned by group-like elements are proved directly.
In every other case take a positive star on the algebra by Wedderburn. No compatibility
with Δ is assumed. The two hypotheses imply that three independent algebra automorphisms
can move D into the self-adjoint subspace. Pulling the star back separately on each
leg and cancelling the first leg then gives a Kac structure.

The use of a faithful star representation follows the corrected problem statement.
See also @doncan-orozco's R1 for the passage from semilinear maps to StarRing.
The route here requires no twist or assumptions on associators.
-/

namespace OMA.R_mo_324111_c2_R2

open TensorProduct Coalgebra Bialgebra HopfAlgebra
open scoped ComplexConjugate
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

-- Split the kernel of any character, in particular the counit.
lemma normalized [IsSemisimpleRing H] (e : H →ₐ[ℂ] ℂ) :
    ∃ t : H, e t = 1 ∧ ∀ a : H, a * t = e a • t := by
  obtain ⟨J, hJ⟩ := exists_isCompl (RingHom.ker e)
  have h : (1 : H) ∈ RingHom.ker e ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨x, hx, t, ht, he⟩ := Submodule.mem_sup.mp h
  have h1 : e t = 1 := by
    simpa [RingHom.mem_ker.mp hx] using congrArg e he
  refine ⟨t, h1, fun a => sub_eq_zero.mp ?_⟩
  change a * t - e a • t = 0
  apply Submodule.disjoint_def.mp hJ.disjoint
  · rw [RingHom.mem_ker]
    simp [h1]
  · rw [Algebra.smul_def]
    exact J.sub_mem (J.mul_mem_left _ ht) (J.mul_mem_left _ ht)

-- Move a left translation on the second leg through the integral.
lemma slide (t : H) (ht : ∀ a : H, a * t = counit (R := ℂ) a • t) (a : H) :
    ((1 : H) ⊗ₜ[ℂ] a) * comul (R := ℂ) t =
    (antipode ℂ a ⊗ₜ[ℂ] (1 : H)) * comul (R := ℂ) t := by
  let F := TensorProduct.lift ((LinearMap.mul ℂ (H ⊗[ℂ] H)) ∘ₗ
    ((TensorProduct.mk ℂ H H).flip 1) ∘ₗ antipode ℂ)
  have key (x : H ⊗[ℂ] H) (y : H) :
      F ((TensorProduct.assoc ℂ H H H) (x ⊗ₜ[ℂ] y)) =
        (LinearMap.mul' ℂ H (LinearMap.rTensor H (antipode ℂ) x)) ⊗ₜ[ℂ] y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [F, Algebra.TensorProduct.tmul_mul_tmul]
    | add u v hu hv => simp [add_tmul, hu, hv]
  let r := Coalgebra.Repr.arbitrary ℂ a
  have he := congrArg F (coassoc_apply (R := ℂ) a)
  rw [← r.eq] at he
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, key,
    mul_antipode_rTensor_comul_apply] at he
  have hh : (1 : H) ⊗ₜ[ℂ] a =
      ∑ i ∈ r.index, (antipode ℂ (r.left i) ⊗ₜ[ℂ] (1 : H)) * comul (R := ℂ) (r.right i) := by
    refine Eq.trans ?_ (he.trans ?_)
    swap
    · simp [F]
    conv_lhs => rw [← sum_counit_smul r, TensorProduct.tmul_sum]
    simp [Algebra.algebraMap_eq_smul_one, tmul_smul, ← TensorProduct.smul_tmul']
  rw [hh, Finset.sum_mul]
  have he' := congrArg (TensorProduct.rid ℂ H)
    (sum_map_tmul_counit_eq (antipode ℂ) a (repr := r))
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at he'
  conv_rhs => rw [← he', TensorProduct.sum_tmul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← comul_mul, ht, map_smul, mul_smul_comm,
    ← TensorProduct.smul_tmul', smul_mul_assoc]

-- Two conjugate-linear maps agreeing on all first-leg slices of Δt agree everywhere.
lemma slices_span {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ H] (t : H) (he : counit (R := ℂ) t = 1)
    (ht : ∀ a : H, a * t = counit (R := ℂ) a • t)
    (f g : H →ₛₗ[starRingEnd ℂ] V)
    (h : ∀ p : H →ₗ[ℂ] ℂ,
      f (TensorProduct.lid ℂ H (LinearMap.rTensor H p (comul (R := ℂ) t))) =
      g (TensorProduct.lid ℂ H (LinearMap.rTensor H p (comul (R := ℂ) t)))) : f = g := by
  let b := Module.finBasis ℂ H
  let sl := fun p : H →ₗ[ℂ] ℂ => (TensorProduct.lid ℂ H).toLinearMap ∘ₗ p.rTensor H
  have hs (p : H →ₗ[ℂ] ℂ) (a : H) :
      a * sl p (comul (R := ℂ) t) =
      sl (p ∘ₗ LinearMap.mulLeft ℂ (antipode ℂ a)) (comul (R := ℂ) t) := by
    have hL (u : H ⊗[ℂ] H) : sl p ((1 ⊗ₜ[ℂ] a) * u) = a * sl p u := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [sl, Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
    have hR (u : H ⊗[ℂ] H) : sl p ((antipode ℂ a ⊗ₜ[ℂ] 1) * u) =
        sl (p ∘ₗ LinearMap.mulLeft ℂ (antipode ℂ a)) u := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [sl, Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add]
    rw [← hL, slide t ht a, hR]
  have expand (u : H ⊗[ℂ] H) : ∑ i, b i ⊗ₜ[ℂ] sl (b.coord i) u = u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      conv_rhs => rw [← b.sum_repr x, TensorProduct.sum_tmul]
      simp [sl, TensorProduct.smul_tmul]
    | add u v hu hv => simp [tmul_add, Finset.sum_add_distrib, hu, hv]
  let r : Coalgebra.Repr ℂ t (Fin (Module.finrank ℂ H)) :=
    ⟨Finset.univ, b, fun i => sl (b.coord i) (comul (R := ℂ) t), expand _⟩
  have h1 := sum_antipode_mul_eq_algebraMap_counit r
  rw [he, map_one] at h1
  ext a
  have ha : a = ∑ i ∈ r.index, (a * antipode ℂ (r.left i)) * r.right i := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h1, mul_one]
  rw [ha, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f (_ * sl (b.coord i) _) = g (_ * sl (b.coord i) _)
  rw [hs]
  apply h

-- An involution on the first leg can be cancelled against the full tensor Δt.
lemma cancel_first {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ H] (t : H) (he : counit (R := ℂ) t = 1)
    (ht : ∀ a : H, a * t = counit (R := ℂ) a • t)
    (s : H →ₛₗ[starRingEnd ℂ] H) (hs : ∀ a, s (s a) = a)
    (f g : H →ₛₗ[starRingEnd ℂ] V)
    (h : TensorProduct.map s f (comul (R := ℂ) t) =
         TensorProduct.map s g (comul (R := ℂ) t)) : f = g := by
  apply slices_span t he ht
  intro p
  let q : H →ₗ[ℂ] ℂ := (starRingEnd ℂ).toSemilinearMap.comp (p.comp s)
  have hq (x : H) : q (s x) = conj (p x) := by
    change conj (p (s (s x))) = _
    rw [hs]
  have aux (k : H →ₛₗ[starRingEnd ℂ] V) (u : H ⊗[ℂ] H) :
      TensorProduct.lid ℂ V (q.rTensor V (TensorProduct.map s k u)) =
      k (TensorProduct.lid ℂ H (p.rTensor H u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hq, LinearMap.map_smulₛₗ]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [← aux, ← aux g, h]

-- Contract the second and third legs separately and cancel twice.
lemma compare_legs [Module.Finite ℂ H] (t : H) (he : counit (R := ℂ) t = 1)
    (ht : ∀ a : H, a * t = counit (R := ℂ) a • t)
    (s f g : H →ₛₗ[starRingEnd ℂ] H) (hs : ∀ a, s (s a) = a)
    (hf : ∀ a, counit (R := ℂ) (f a) = conj (counit (R := ℂ) a))
    (hg : ∀ a, counit (R := ℂ) (g a) = conj (counit (R := ℂ) a))
    (hd : TensorProduct.map s (TensorProduct.map f g)
      (LinearMap.lTensor H (comul (R := ℂ) (A := H)) (comul (R := ℂ) t)) =
      LinearMap.lTensor H (comul (R := ℂ) (A := H)) (comul (R := ℂ) t)) :
    ∀ a, comul (R := ℂ) (f a) =
        TensorProduct.map f f (comul (R := ℂ) a) := by
  let d := comul (R := ℂ) (A := H)
  let e := counit (R := ℂ) (A := H)
  let L := (TensorProduct.lid ℂ H).toLinearMap ∘ₗ e.rTensor H
  let R := (TensorProduct.rid ℂ H).toLinearMap ∘ₗ e.lTensor H
  have hL (a : H) : L (d a) = a := by simp [L, e, d]
  have hR (a : H) : R (d a) = a := by simp [R, e, d]
  have hfl (z : H ⊗[ℂ] H) : L (TensorProduct.map f g z) = g (L z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [L, e, hf, LinearMap.map_smulₛₗ]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hgr (z : H ⊗[ℂ] H) : R (TensorProduct.map f g z) = f (R z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [R, e, hg, LinearMap.map_smulₛₗ]
    | add u v hu hv => simp only [map_add, hu, hv]
  have drop (p : H ⊗[ℂ] H →ₗ[ℂ] H) (u : H →ₛₗ[starRingEnd ℂ] H)
      (hp : ∀ a, p (d a) = a) (hu : ∀ z, p (TensorProduct.map f g z) = u (p z)) :
      TensorProduct.map s u (d t) = d t := by
    have h1 (z : H ⊗[ℂ] H) : p.lTensor H (TensorProduct.map s (TensorProduct.map f g)
        (d.lTensor H z)) = TensorProduct.map s u z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hu, hp]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h2 (z : H ⊗[ℂ] H) : p.lTensor H (d.lTensor H z) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hp]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [← h1]
    exact (congrArg (p.lTensor H) hd).trans (h2 _)
  have htf := drop R f hR hgr
  have hfg := cancel_first t he ht s hs f g (htf.trans (drop L g hL hfl).symm)
  subst g
  have h1 (u : H ⊗[ℂ] H) :
      TensorProduct.map s (d.comp f) u =
      d.lTensor H (TensorProduct.map s f u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 (u : H ⊗[ℂ] H) :
      TensorProduct.map s ((TensorProduct.map f f).comp d) u =
      TensorProduct.map s (TensorProduct.map f f) (d.lTensor H u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h3 : d.comp f = (TensorProduct.map f f).comp d := by
    apply cancel_first t he ht s hs
    rw [h1, h2]
    change d.lTensor H (TensorProduct.map s f (d t)) = _
    rw [htf]
    exact hd.symm
  exact fun a => LinearMap.congr_fun h3 a

-- A faithful matrix star intertwines any character with complex conjugation.
open scoped ComplexOrder in
lemma respect_char (e : H →ₐ[ℂ] ℂ) (t : H) (he : e t = 1)
    (ht : ∀ a : H, a * t = e a • t)
    (f : H →ₛₗ[starRingEnd ℂ] H) (hm : ∀ a b, f (a * b) = f b * f a)
    {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hi : Function.Injective φ)
    (hp : ∀ a, φ (f a) = (φ a).conjTranspose) :
    ∀ a, e (f a) = conj (e a) := by
  have hn : e (f t) ≠ 0 := by
    intro hh
    have h0 := ht (f t)
    rw [hh, zero_smul] at h0
    have h1 := congrArg φ h0
    rw [map_mul, hp, map_zero, Matrix.conjTranspose_mul_self_eq_zero] at h1
    have h2 := hi (h1.trans (map_zero φ).symm)
    simp [h2] at he
  intro a
  have h := congrArg f (ht a)
  rw [hm, LinearMap.map_smulₛₗ] at h
  have h' := congrArg e h
  rw [map_mul, map_smul, smul_eq_mul, mul_comm (starRingEnd ℂ _)] at h'
  exact mul_left_cancel₀ hn h'

-- Start with the ordinary block adjoint, independently of the coproduct.
lemma initial_star [Module.Finite ℂ H] [IsSemisimpleRing H] :
    ∃ (_ : StarRing H) (_ : StarModule ℂ H) (n : ℕ)
      (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      Function.Injective φ ∧ ∀ a, φ (star a) = (φ a).conjTranspose := by
  obtain ⟨n, d, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ H
  let s : StarRing H :=
    { star := fun a => e.symm (star (e a))
      star_involutive := fun a => by simp
      star_mul := fun a b => by simp [star_mul]
      star_add := fun a b => by simp }
  let sm : StarModule ℂ H := ⟨fun c a => by
    change e.symm (star (e (c • a))) = star c • e.symm (star (e a))
    simp [star_smul]⟩
  let k := fun i => Fin (d i)
  let B := AlgHom.mk' (R := ℂ) (Matrix.blockDiagonal'RingHom k ℂ)
    (fun c x => Matrix.blockDiagonal'_smul c x)
  let r := Fintype.equivFin (Sigma k)
  let u := Matrix.reindexAlgEquiv ℂ ℂ r
  refine ⟨s, sm, _, u.toAlgHom.comp (B.comp e.toAlgHom), ?_, ?_⟩
  · exact u.injective.comp ((show Function.Injective B from
      Matrix.blockDiagonal'_injective).comp e.injective)
  · intro a
    change Matrix.reindex r r (Matrix.blockDiagonal' (e (e.symm (star (e a))))) =
      (Matrix.reindex r r (Matrix.blockDiagonal' (e a))).conjTranspose
    rw [e.apply_symm_apply, Matrix.conjTranspose_reindex, Matrix.blockDiagonal'_conjTranspose]
    rfl

section
variable [StarRing H] [StarModule ℂ H]

lemma twist_by (e : H ≃ₐ[ℂ] H) :
    ∃ u : H →ₛₗ[starRingEnd ℂ] H,
    (∀ a, u a = e.symm (star (e a))) ∧
    (∀ a b, u (a * b) = u b * u a) ∧
    ∀ a, u (u a) = a := by
  refine ⟨e.symm.toLinearMap.comp ((starLinearEquiv ℂ (A := H)).toLinearMap.comp
    e.toLinearMap), fun a => rfl, ?_, ?_⟩
  · intro a b
    change e.symm (star (e (a*b))) = e.symm (star (e b)) * e.symm (star (e a))
    simp [star_mul]
  · intro a
    change e.symm (star (e (e.symm (star (e a))))) = a
    simp

lemma triple_pull (a b c : H ≃ₐ[ℂ] H) (s f g : H →ₛₗ[starRingEnd ℂ] H)
    (ha : ∀ x, s x = a.symm (star (a x)))
    (hb : ∀ x, f x = b.symm (star (b x)))
    (hc : ∀ x, g x = c.symm (star (c x)))
    (D : H ⊗[ℂ] (H ⊗[ℂ] H))
    (hd : let Y := TensorProduct.map a.toLinearMap
              (TensorProduct.map b.toLinearMap c.toLinearMap) D
          star Y = Y) :
    TensorProduct.map s (TensorProduct.map f g) D = D := by
  let F := TensorProduct.map a.toLinearMap (TensorProduct.map b.toLinearMap c.toLinearMap)
  let G := TensorProduct.map a.symm.toLinearMap
    (TensorProduct.map b.symm.toLinearMap c.symm.toLinearMap)
  have aux (X : H ⊗[ℂ] (H ⊗[ℂ] H)) :
      G (star (F X)) = TensorProduct.map s (TensorProduct.map f g) X ∧ G (F X) = X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, star_add, hx.1, hy.1, hx.2, hy.2, and_self]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul y z => simp [F, G, ha, hb, hc]
      | add y z hy hz => simp only [tmul_add, map_add, star_add, hy.1, hz.1, hy.2, hz.2, and_self]
  exact (aux D).1.symm.trans ((congrArg G hd).trans (aux D).2)

-- One self-adjoint translate of D suffices, even with independent automorphisms.
lemma projection_kac [Module.Finite ℂ H] (t : H) (he : counit (R := ℂ) t = 1)
    (ht : ∀ a : H, a * t = counit (R := ℂ) a • t)
    {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hi : Function.Injective φ)
    (hp : ∀ a, φ (star a) = (φ a).conjTranspose)
    (a b c : H ≃ₐ[ℂ] H)
    (hd : let Y := TensorProduct.map a.toLinearMap
              (TensorProduct.map b.toLinearMap c.toLinearMap)
              (LinearMap.lTensor H (comul (R := ℂ) (A := H)) (comul (R := ℂ) t))
          star Y = Y) :
    Nonempty (OMA.S_mo_324111_c2.KacStructure H) := by
  obtain ⟨s, ha, _, hs⟩ := twist_by a
  obtain ⟨f, hb, mf, if'⟩ := twist_by b
  obtain ⟨g, hc, mg, _⟩ := twist_by c
  have pb : ∀ x, (φ.comp b.toAlgHom) (f x) = ((φ.comp b.toAlgHom) x).conjTranspose := by
    intro x
    change φ (b (f x)) = (φ (b x)).conjTranspose
    rw [hb, b.apply_symm_apply, hp]
  have pc : ∀ x, (φ.comp c.toAlgHom) (g x) = ((φ.comp c.toAlgHom) x).conjTranspose := by
    intro x
    change φ (c (g x)) = (φ (c x)).conjTranspose
    rw [hc, c.apply_symm_apply, hp]
  have hf := respect_char (counitAlgHom ℂ H) t he ht f mf (φ.comp b.toAlgHom) (hi.comp b.injective) pb
  have hg := respect_char (counitAlgHom ℂ H) t he ht g mg (φ.comp c.toAlgHom) (hi.comp c.injective) pc
  have hcom := compare_legs t he ht s f g hs hf hg
    (triple_pull a b c s f g ha hb hc _ hd)
  let sr : StarRing H :=
    { star := f
      star_involutive := if'
      star_mul := mf
      star_add := map_add f }
  let sm : StarModule ℂ H := ⟨fun r x => LinearMap.map_smulₛₗ f r x⟩
  refine ⟨⟨sr, sm, ?_, n, φ.comp b.toAlgHom, hi.comp b.injective, pb⟩⟩
  intro x
  change comul (R := ℂ) (f x) = star (comul (R := ℂ) x)
  rw [hcom]
  induction comul (R := ℂ) x using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rfl
  | add y z hy hz => rw [map_add, hy, hz, star_add]

end

-- Matrix units force each block of a commutative semisimple algebra to have size one.
lemma character_basis [Module.Finite ℂ H] [IsSemisimpleRing H]
    (hc : ∀ a b : H, a * b = b * a) :
    ∃ (n : ℕ) (χ : Fin n → H →ₐ[ℂ] ℂ) (v : Fin n → H), ∀ x, ∑ i, χ i x • v i = x := by
  classical
  obtain ⟨n, d, hn, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ H
  let A := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ
  let p := fun i => (Pi.evalAlgHom ℂ A i).comp e.toAlgHom
  have hs (i : Fin n) : Function.Surjective (p i) := by
    intro y
    refine ⟨e.symm (Pi.single i y), ?_⟩
    change e _ i = _
    simp
  have hsub (i : Fin n) : Subsingleton (Fin (d i)) := by
    constructor
    intro j k
    obtain ⟨x, hx⟩ := hs i (Matrix.single j k 1)
    obtain ⟨y, hy⟩ := hs i (Matrix.single k j 1)
    have h := congrArg (p i) (hc x y)
    rw [map_mul, map_mul, hx, hy, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, one_mul] at h
    by_contra hne
    have h' := congrArg (fun B => B j j) h
    simp [Ne.symm hne] at h'
  let ev : ∀ i, A i →ₐ[ℂ] ℂ := fun i =>
    { toFun := fun x => x 0 0
      map_one' := by change (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) 0 0 = 1; simp
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := by
        intro x y
        change (x * y) 0 0 = x 0 0 * y 0 0
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (d i))]
        · intro j _ h; exact (h (Subsingleton.elim _ _)).elim
        · simp
      commutes' := by
        intro c
        change (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c) 0 0 = c
        simp [Algebra.algebraMap_eq_smul_one] }
  let χ := fun i => (ev i).comp (p i)
  refine ⟨n, χ, fun i => e.symm (Pi.single i 1), fun x => ?_⟩
  apply e.injective
  rw [map_sum]
  simp only [map_smul, e.apply_symm_apply]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.single_eq_same]
    ext j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    change (e x i 0 0 • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) 0 0 = e x i 0 0
    simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

-- Pairs of characters detect the coproduct and their convolution is a character.
lemma commutative_kac [Module.Finite ℂ H] [IsSemisimpleRing H]
    (hc : ∀ a b : H, a * b = b * a) :
    Nonempty (OMA.S_mo_324111_c2.KacStructure H) := by
  obtain ⟨sr, sm, n, φ, hi, hp⟩ := initial_star (H := H)
  have hstar (p : H →ₐ[ℂ] ℂ) (a : H) : p (star a) = conj (p a) := by
    obtain ⟨t, he, ht⟩ := normalized p
    exact respect_char p t he ht (starLinearEquiv ℂ).toLinearMap star_mul φ hi hp a
  obtain ⟨m, χ, v, hv⟩ := character_basis hc
  let ev := fun i j => Algebra.TensorProduct.lift (χ i) (χ j)
    (fun x y => Commute.all (χ i x) (χ j y))
  have expand (z : H ⊗[ℂ] H) :
      ∑ i, ∑ j, ev i j z • (v i ⊗ₜ[ℂ] v j) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      conv_rhs => rw [← hv x, ← hv y, TensorProduct.sum_tmul]
      simp [ev, tmul_sum, ← TensorProduct.smul_tmul',
        tmul_smul, mul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        smul_comm (χ i x) (χ j y) _
    | add x y hx hy => simp [add_smul, Finset.sum_add_distrib, hx, hy]
  have hev (i j : Fin m) (z : H ⊗[ℂ] H) : ev i j (star z) = conj (ev i j z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ev, hstar]
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, map_add]
  refine ⟨⟨sr, sm, ?_, n, φ, hi, hp⟩⟩
  intro a
  let d := comulAlgHom ℂ H
  change d (star a) = star (d a)
  rw [← expand (d (star a)), ← expand (star (d a))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hev]
  exact congrArg (fun c : ℂ => c • (v i ⊗ₜ[ℂ] v j)) (hstar ((ev i j).comp d) a)

-- In the group-like basis, multiplication by a basis vector is a permutation.
lemma grouplike_kac [Module.Finite ℂ H]
    (h : Submodule.span ℂ (Set.range (GroupLike.val (R := ℂ) (A := H))) = ⊤) :
    Nonempty (OMA.S_mo_324111_c2.KacStructure H) := by
  classical
  have li := linearIndep_groupLikeVal (R := ℂ) (A := H)
  let := li.finite
  let := Fintype.ofFinite (GroupLike ℂ H)
  let b := Module.Basis.mk li (ge_of_eq h)
  have hb (i : GroupLike ℂ H) : b i = i.val := Module.Basis.mk_apply _ _ _
  let m := LinearMap.toMatrixAlgEquiv b
  let φ := m.toAlgHom.comp (Algebra.lmul ℂ H)
  have hi : Function.Injective φ := by
    intro a c h
    have eq : Algebra.lmul ℂ H a = Algebra.lmul ℂ H c := m.injective h
    simpa using congrArg (fun f => f 1) eq
  have perm (g i j : GroupLike ℂ H) :
      φ (b g) i j = if g * j = i then 1 else 0 := by
    change LinearMap.toMatrixAlgEquiv b (Algebra.lmul ℂ H (b g)) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    change b.repr (b g * b j) i = _
    have hmul : b g * b j = b (g * j) := by rw [hb, hb, hb, GroupLike.val_mul]
    rw [hmul, b.repr_self, Finsupp.single_apply]
  have hinv (g : GroupLike ℂ H) : φ (b g⁻¹) = (φ (b g)).conjTranspose := by
    ext i j
    rw [Matrix.conjTranspose_apply, perm, perm, inv_mul_eq_iff_eq_mul]
    simp [eq_comm]
  let s : H → H := fun x => ∑ g, conj (b.repr x g) • b g⁻¹
  have hs (x : H) : φ (s x) = (φ x).conjTranspose := by
    conv_rhs => rw [← b.sum_repr x, map_sum, Matrix.conjTranspose_sum]
    simp [s, hinv, Matrix.conjTranspose_smul]
  have sb (g : GroupLike ℂ H) : s (b g) = b g⁻¹ := hi ((hs _).trans (hinv g).symm)
  let sr : StarRing H :=
    { star := s
      star_involutive := fun x => hi (by
        rw [hs, hs, Matrix.conjTranspose_conjTranspose])
      star_add := fun x y => hi (by
        change φ (s (x + y)) = φ (s x + s y)
        rw [hs, map_add, Matrix.conjTranspose_add, map_add, hs, hs])
      star_mul := fun x y => hi (by
        change φ (s (x * y)) = φ (s y * s x)
        rw [hs, map_mul, Matrix.conjTranspose_mul, map_mul, hs, hs]) }
  let sm : StarModule ℂ H := ⟨fun r x => hi (by
    change φ (s (r • x)) = φ (star r • s x)
    rw [hs, map_smul, Matrix.conjTranspose_smul, map_smul, hs])⟩
  let e := Fintype.equivFin (GroupLike ℂ H)
  let r := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨⟨sr, sm, ?_, _, r.toAlgHom.comp φ, r.injective.comp hi, ?_⟩⟩
  · have hg (g : GroupLike ℂ H) : comulAlgHom ℂ H (b g) = b g ⊗ₜ[ℂ] b g := by
      rw [hb]
      exact g.isGroupLikeElem_val.comul_eq_tmul_self
    have hsg (g : GroupLike ℂ H) : star (b g) = b g⁻¹ := sb g
    intro x
    rw [← b.sum_repr x]
    simp only [star_sum, star_smul, hsg, map_sum, map_smul, hg, TensorProduct.star_tmul]
  · intro x
    change Matrix.reindex e e (φ (s x)) = (Matrix.reindex e e (φ x)).conjTranspose
    rw [hs, Matrix.conjTranspose_reindex]

section
variable [StarRing H] [StarModule ℂ H]

lemma reflect_equiv (a : H ≃ₐ[ℂ] H) :
    ∃ b : H ≃ₐ[ℂ] H, ∀ x, star (a x) = b (star x) := by
  let b : H ≃ₐ[ℂ] H :=
    { toFun := fun x => star (a (star x))
      invFun := fun x => star (a.symm (star x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => by simp
      map_mul' := fun x y => by simp [star_mul]
      commutes' := fun r => by simp [Algebra.algebraMap_eq_smul_one, star_smul] }
  exact ⟨b, fun x => by change _ = star (a (star (star x))); rw [star_star]⟩

lemma reflect_invariant (p : H ⊗[ℂ] (H ⊗[ℂ] H) → ℂ)
    (hp : ∀ (a b c : H ≃ₐ[ℂ] H) X, p (TensorProduct.map a.toLinearMap
      (TensorProduct.map b.toLinearMap c.toLinearMap) X) = p X)
    (a b c : H ≃ₐ[ℂ] H) X :
    p (star (TensorProduct.map a.toLinearMap
      (TensorProduct.map b.toLinearMap c.toLinearMap) X)) = p (star X) := by
  obtain ⟨u, hu⟩ := reflect_equiv a
  obtain ⟨v, hv⟩ := reflect_equiv b
  obtain ⟨w, hw⟩ := reflect_equiv c
  refine Eq.trans ?_ (hp u v w (star X))
  apply congrArg p
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, star_add, hx, hy]
  | tmul x y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp [hu, hv, hw]
    | add y z hy hz => simp only [tmul_add, map_add, star_add, hy, hz]

end

lemma reflection_polynomial {E : Type} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E]
    {m : ℕ} (P : Fin m → E → ℂ)
    (hp : ∀ i x y, ∃ q : Polynomial ℂ, ∀ z : ℂ, P i (x + z • y) = q.eval z)
    (x y : E) : ∃ q : Polynomial ℂ, ∀ z : ℂ,
      (∑ i, conj (P i (star (x + z • y))) * P i (x + z • y)) = q.eval z := by
  choose p h using fun i => hp i x y
  choose r k using fun i => hp i (star x) (star y)
  refine ⟨∑ i, (r i).map (starRingEnd ℂ) * p i, fun z => ?_⟩
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, h, star_add, star_smul, Complex.star_def, k,
    ← Polynomial.eval_map_apply, Complex.conj_conj]

lemma reflection_vanishes {E : Type} {m : ℕ} (P : Fin m → E → ℂ)
    (X : E)
    (h : ¬ 0 < (∑ i, conj (P i X) * P i X).re) :
    ∀ i, P i X = 0 := by
  intro i
  by_contra hi
  apply h
  rw [Complex.re_sum]
  apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, ?_⟩
  · intro j _
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (P j X).re, sq_nonneg (P j X).im]
  · rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have he := Complex.normSq_pos.mpr hi
    rw [Complex.normSq_apply] at he
    linarith

/-- Complex orbit separation. The zero locus is to be exactly the orbit of D.
Polynomiality is expressed by restriction to complex affine lines.

A possible route is to prove this orbit closed and of maximal dimension, then use
the reductive affine quotient. Compare Meir, arXiv:1506.00314, sections 2 and 3,
for a different tensor. For inner automorphisms A,B,C the three counit contractions
are A Q Bᵀ, A Q Cᵀ, B Q Cᵀ with Q = Δt nonsingular by the slice lemma. Their
determinants persist in a limit, so ratios recover A B⁻¹ and B C⁻¹ and reduce
degenerations to diagonal ones. There one can recover the coproduct by inverting
the contraction, and try to rule out lower-dimensional boundary orbits by finiteness
of Hopf automorphisms. The full algebra automorphism group adds finite permutations
of isomorphic simple blocks. This orbit argument is still to be formalized. -/
def H1 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H],
    (¬ ∀ a b : H, a * b = b * a) →
    Submodule.span ℂ (Set.range (GroupLike.val (R := ℂ) (A := H))) ≠ ⊤ →
    ∀ t : H, counit (R := ℂ) t = 1 → (∀ a : H, a * t = counit (R := ℂ) a • t) →
    let D := LinearMap.lTensor H (comul (R := ℂ) (A := H)) (comul (R := ℂ) t)
    ∃ (m : ℕ) (P : Fin m → H ⊗[ℂ] (H ⊗[ℂ] H) → ℂ),
      (∀ i x y, ∃ q : Polynomial ℂ, ∀ z : ℂ, P i (x + z • y) = q.eval z) ∧
      (∀ i (a b c : H ≃ₐ[ℂ] H) X, P i (TensorProduct.map a.toLinearMap
        (TensorProduct.map b.toLinearMap c.toLinearMap) X) = P i X) ∧
      (∀ i, P i D = 0) ∧
      ∀ X, (∀ i, P i X = 0) → ∃ a b c : H ≃ₐ[ℂ] H,
        TensorProduct.map a.toLinearMap (TensorProduct.map b.toLinearMap c.toLinearMap) D = X

/-- Scalar nonvanishing. For an arbitrary faithful algebra star, test a single
invariant polynomial, real and strictly positive on the whole self-adjoint subspace.
The assertion concerns just its value at the integral tensor. This is the open
positivity issue. Trace contractions in the three legs give concrete tests.

In the proof below we sum products of each separating polynomial with its reflected
polynomial. Reflection preserves invariance and polynomiality. On self-adjoint inputs
this sum is a sum of norm squares, so a failure of strict positivity gives a common
zero. No compactness or lower bound away from zero is needed. -/
def H2 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H]
    [StarRing H] [StarModule ℂ H],
    (∃ (n : ℕ) (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      Function.Injective φ ∧ ∀ a, φ (star a) = (φ a).conjTranspose) →
    (¬ ∀ a b : H, a * b = b * a) →
    Submodule.span ℂ (Set.range (GroupLike.val (R := ℂ) (A := H))) ≠ ⊤ →
    ∀ t : H, counit (R := ℂ) t = 1 → (∀ a : H, a * t = counit (R := ℂ) a • t) →
    let D := LinearMap.lTensor H (comul (R := ℂ) (A := H)) (comul (R := ℂ) t)
    ∀ p : H ⊗[ℂ] (H ⊗[ℂ] H) → ℂ,
      (∀ x y, ∃ q : Polynomial ℂ, ∀ z : ℂ, p (x + z • y) = q.eval z) →
      (∀ (a b c : H ≃ₐ[ℂ] H) X, p (TensorProduct.map a.toLinearMap
        (TensorProduct.map b.toLinearMap c.toLinearMap) X) = p X) →
      (∀ X, p (star X) = conj (p X)) →
      (∀ X, star X = X → 0 < (p X).re) → p D ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_324111_c2.main := by
  intro sep transfer H _ _ _ _
  by_cases hc : ∀ a b : H, a * b = b * a
  · exact commutative_kac hc
  by_cases hg : Submodule.span ℂ (Set.range (GroupLike.val (R := ℂ) (A := H))) = ⊤
  · exact grouplike_kac hg
  obtain ⟨t, he, ht⟩ := normalized (counitAlgHom ℂ H)
  obtain ⟨sr, sm, n, φ, hi, hp⟩ := initial_star (H := H)
  obtain ⟨m, P, hpoly, hinv, hzero, horbit⟩ := sep H hc hg t he ht
  let p := fun X => ∑ i, conj (P i (star X)) * P i X
  have h : ¬ ∀ X, star X = X → 0 < (p X).re := by
    intro hpos
    refine transfer H ⟨n, φ, hi, hp⟩ hc hg t he ht p
      (reflection_polynomial P hpoly) ?_ ?_ hpos ?_
    · intro a b c X
      exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
        (congrArg (starRingEnd ℂ) (reflect_invariant _ (hinv i) a b c X)) (hinv i a b c X)
    · intro X
      simp [p, mul_comm]
    · simp [p, hzero]
  push Not at h
  obtain ⟨X, hx, hle⟩ := h
  have hx' : ∀ i, P i X = 0 := by
    apply reflection_vanishes P
    simpa only [p, hx, not_lt] using hle
  obtain ⟨a, b, c, habc⟩ := horbit X hx'
  exact projection_kac t he ht φ hi hp a b c (by rw [habc]; exact hx)

end OMA.R_mo_324111_c2_R2
