import OMAStatements.S_mo_83254
import Mathlib

open MO83254 LinearAlgebra Submonoid

section
variable {E B : Type} [Ring E] [Algebra ℂ E] [Semiring B] [Algebra ℂ B]

theorem H {f g : GP E →ₐ[ℂ] B} (h : f.comp (coeff E) = g.comp (coeff E)) (k : f (x E) = g (x E)) : f = g :=
  (FreeProduct.lift ℂ (Factors E)).symm.injective (by
    funext j
    cases j
    exacts [h, Polynomial.algHom_ext k])

theorem K (f : E →ₐ[ℂ] B) (t) : gpLift f t (x E) = t :=
  (DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ (Factors E) (factorMaps f t) (i := true)) Polynomial.X).trans (Polynomial.aeval_X t)

theorem L (f : E →ₐ[ℂ] B) (t a) : gpLift f t (coeff E a) = f a :=
  DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ (Factors E) (factorMaps f t) (i := false)) a
end

-- r i, s i are the coordinate maps of a splitting of sequences into infinitely many copies. They
-- write constants and sums as products of linear factors, so the products form a subalgebra S; it
-- contains the coefficients and the variable, hence is everything by the universal property H.
theorem OMA.solution : type_of% @OMA.S_mo_83254.main := by
  intro n
  let e : _ →ₐ[ℂ] CoeffEnd n := Algebra.lsmul ℂ (A := GP (Mat n)) ℂ _
  have i : Function.Injective e := fun a b h => by simpa [e] using congrFun (LinearMap.congr_fun h 1) 0
  have c : Function.Injective (coeff (Mat n)) := fun a b h => by simpa [eval, L] using congrArg (eval 0) h
  have := c.nontrivial
  refine ⟨e.comp (coeff (Mat n)), i.comp c, fun a b h => i ?_, ?_⟩
  · have : (eval (e (x (Mat n)))).comp (gpMap (e.comp (coeff (Mat n)))) = e := by
      refine H (B := CoeffEnd n) (AlgHom.ext fun a => ?_) ?_ <;> simp [eval, gpMap, L, K]
    rw [← this]
    exact congrArg (eval _) h
  let C := coeff (CoeffEnd n)
  let X := x (CoeffEnd n)
  have Y t a : eval t (C a) = a := L ..
  have Z (t : CoeffEnd n) : eval t X = t := K ..
  refine ⟨fun a => ⟨fun h => Subring.mem_center_iff.2 fun t => ?_, fun h => ?_⟩, ?_⟩
  · simpa [C, X, Y, Z] using (congrArg (eval t) h.eq).symm
  · obtain ⟨z, rfl⟩ := Algebra.IsCentral.out (K := ℂ) (show a ∈ Subalgebra.center ℂ _ from h)
    exact (C.commutes z).symm ▸ Algebra.commutes _ _
  let r (i : ℕ) : CoeffEnd n := .funLeft ℂ _ (Nat.pair i)
  let s (i : ℕ) : CoeffEnd n := .pi fun k => if k.unpair.1 = i then .proj k.unpair.2 else 0
  have q i j : r i * s j = if i = j then 1 else 0 := by
    ext v k
    by_cases h : i = j <;> simp [r, s, h]
  have R i j z : C (r i) * (C (s j) * z) = if i = j then z else 0 := by
    rw [← mul_assoc, ← map_mul, q]
    split_ifs <;> simp
  have Q i j : C (r i) * C (s j) = if i = j then 1 else 0 := by simpa using R i j 1
  let G := {g | ∃ a b c : CoeffEnd n, b ≠ 0 ∧ c ≠ 0 ∧ g = C a + C b * X * C c ∧ ∀ d, g ≠ C d}
  suffices h : ∀ f, f ∈ closure G from fun f => (exists_list_of_mem_closure (h f)).imp fun _ h => h.symm
  have N a b c (u : b ≠ 0) (v : c ≠ 0) : C a + C b * X * C c ∈ closure G := by
    refine subset_closure ⟨a, b, c, u, v, rfl, fun d h => ?_⟩
    have o t : a + b * t * c = d := by simpa [Y, Z] using congrArg (eval t) h
    have ⟨v, w⟩ := DFunLike.ne_iff.1 v
    have ⟨l, m⟩ := Module.Projective.exists_dual_eq_one ℂ w
    refine u (LinearMap.ext fun u => ?_)
    simpa [m, ← o 0] using LinearMap.congr_fun (o (l.smulRight u)) v
  have T a : C a ∈ closure G := by
    convert mul_mem (N (a * r 0) 1 (r 2) one_ne_zero fun h => by simpa [h] using q 2 2) (N (s 0) (s 1) 1 (fun h => by simpa [h] using q 1 1) one_ne_zero)
    simp [mul_add, add_mul, mul_assoc, Q, R]
  let M := closure {g | ∃ a b c, C a + C b * X * C c = g}
  have V a b c : C a + C b * X * C c ∈ M := subset_closure ⟨a, b, c, rfl⟩
  have W a : C a ∈ M := by simpa using V a 0 0
  have A i j (h : i ≠ j) f (k : f ∈ M) : C (s i) * f * C (r i) + C (s j) * C (r j) ∈ M := by
    induction k using closure_induction with
    | mem g k =>
      obtain ⟨a, b, c, rfl⟩ := k
      convert V (s i * a * r i + s j * r j) (s i * b) (c * r i) using 1
      simp [mul_add, add_mul, mul_assoc]
      abel
    | one => simpa using W (s i * r i + s j * r j)
    | mul f g _ _ k l =>
      convert mul_mem k l using 1
      simp [mul_add, add_mul, mul_assoc, R, h, h.symm]
  let S : Subalgebra ℂ _ := { M with
    add_mem' := fun {f g} k l => by
      convert mul_mem (mul_mem (mul_mem (W (r 0 + r 1)) (A 0 1 (by simp) f k)) (A 1 0 (by simp) g l)) (W (s 0 + s 1))
      simp [mul_add, add_mul, mul_assoc, Q, R]
    algebraMap_mem' := fun z => C.commutes z ▸ W _ }
  intro f
  let g : _ →ₐ[ℂ] S := gpLift (E := CoeffEnd n) (C.codRestrict S W) ⟨X, show X ∈ M by simpa using V 0 1 1⟩
  have o : f = g f := DFunLike.congr_fun (H (f := .id ℂ _) (g := S.val.comp g) (AlgHom.ext fun a => by simp [g, L, C]) (by simp [g, K, X])) f
  refine closure_le.2 ?_ (by rw [o]; exact (g f).2 : f ∈ M)
  rintro _ ⟨a, b, c, rfl⟩
  by_cases u : b = 0
  · simpa [u] using T a
  by_cases v : c = 0
  · simpa [v] using T a
  exact N a b c u v
