import OMAStatements.S_mo_269088
import Mathlib

-- Problem: mo-269088
-- Upstream: https://mathoverflow.net/questions/269088
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Idea: one five-term diagram lemma J (injectivity plus a map onto the kernel in the next degree) serves the free case,
-- the torsion-free case and the full exact sequence; when the next kernel vanishes (Z') it gives bijectivity.

open OMA.S_mo_269088 Function

universe u

section
variable {X Y Z U V W P Q R : Type u}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]

theorem E {f : X → Y} {g : Y → Z} {h : U → V} {k : V → W} (a : Exact f g) (b : Exact h k) :
    Exact (Prod.map f h) (Prod.map g k) := fun ⟨y, v⟩ => by simpa using and_congr (a y) (b v)

theorem J {f : X →ₗ[ℤ] Y} {g : Y →ₗ[ℤ] Z} {h : U →ₗ[ℤ] V} {k : V →ₗ[ℤ] W} {d : W →ₗ[ℤ] P} {l : P →ₗ[ℤ] Q}
    {a : X →ₗ[ℤ] U} {b : Y →ₗ[ℤ] V} {c : Z →ₗ[ℤ] W} {m : R →ₗ[ℤ] P} {S : Type u} [AddCommGroup S] {n : S →ₗ[ℤ] Q} {o : R →ₗ[ℤ] S}
    (e : h.comp a = b.comp f) (s : k.comp b = c.comp g) (q : l.comp m = n.comp o)
    (ha : Bijective a) (hb : Bijective b) (hm : Bijective m) (hn : Bijective n)
    (t : Exact f g) (u : Surjective g) (p : Exact h k) (r : Exact k d) (v : Exact d l) :
    Injective c ∧ ∃ t : W →ₗ[ℤ] LinearMap.ker o, Exact c t ∧ Surjective t := by
  let i := LinearEquiv.ofBijective m hm
  have j x : m (i.symm x) = x := i.apply_symm_apply x
  have q x : l (m x) = n (o x) := congr($q x)
  have s x : k (b x) = c (g x) := congr($s x)
  refine ⟨LinearMap.injective_of_surjective_of_injective_of_right_exact _ _ _ _ _ _ _ e (LinearMap.ext s) t p ha.2 hb.1 u, (i.symm.toLinearMap.comp d).codRestrict _ fun x => hn.1 (by simp [← q, j, v.apply_apply_eq_zero]), fun y => ?_, fun ⟨x, z⟩ => ?_⟩
  · rw [← Subtype.val_inj]
    exact (map_eq_zero_iff _ i.symm.injective).trans ((r y).trans (by simp [hb.2.exists, u.exists, s]))
  · have ⟨y, w⟩ := (v (m x)).1 (by simp_all)
    exact ⟨y, Subtype.ext (i.symm_apply_eq.2 w)⟩

theorem Z' {c : X →ₗ[ℤ] Y} {o : U →ₗ[ℤ] V} (i : Injective o) (h : Injective c ∧ ∃ t : Y →ₗ[ℤ] LinearMap.ker o, Exact c t ∧ Surjective t) : Bijective c :=
  have ⟨j, t, e, _⟩ := h
  ⟨j, fun y => (e y).1 (Subtype.ext (i ((t y).2.trans (map_zero _).symm)))⟩
end

variable (S : KunnethSystem.{u})

instance I A i : AddCommGroup (S.K A i) := S.kGroup A i

variable {S}

theorem N {C F A} {v : S.Hom C F} {m : S.Hom F A} (e : S.IsExactSeq v m) (s : ∀ i, Surjective (S.KMap m i)) j :
    Injective (S.KMap v (j + 1)) := by
  have ⟨d, h⟩ := S.sixTermExact e
  refine (injective_iff_map_eq_zero _).2 fun x y => ?_
  obtain ⟨w, rfl⟩ := ((h j).2.2 x).1 y
  obtain ⟨z, rfl⟩ := s j w
  exact (h j).2.1.apply_apply_eq_zero z

theorem W {C F} (v : S.Hom C F) (B) (h : ∀ i, Bijective (S.KMap v i)) i (a : Bijective (S.alpha C B i)) :
    Bijective (S.KMap (S.rTensor v B) i) ↔ Bijective (S.alpha F B i) := by
  rw [← Bijective.of_comp_iff _ a, ← LinearMap.coe_comp, S.alpha_natural_left]
  exact Bijective.of_comp_iff _ ((TensorProduct.map_bijective (h 0) bijective_id).prodMap (TensorProduct.map_bijective (h 1) bijective_id))

theorem T (y : Hypothesis1 S) (A B) (n : S.IsNuclear A) (f : ∀ i, Module.Free ℤ (S.K B i)) i :
    Bijective (S.alpha A B i) := by
  have b X (n : S.IsNuclear X) (x : ∀ i, Module.Free ℤ (S.K X i)) i : Bijective (S.alpha X B i) :=
    have ⟨D, g, d, h⟩ := S.bootstrap_iso_of_free X x
    (W g B h i (S.alpha_bijective_of_bootstrap B d i)).1 (y D X B g (S.nuclear_of_bootstrap d) n f h i)
  have ⟨C, F, v, m, e, d, c, _, x, s⟩ := S.free_resolution A
  have ⟨_, h⟩ := S.sixTermExact e
  have ⟨_, t⟩ := S.sixTermExact (S.exact_rTensor B n e)
  have z := S.alpha_bijective_of_bootstrap B d
  exact Z' (.prodMap (Module.Flat.rTensor_preserves_injective_linearMap _ (N e s 1)) (Module.Flat.rTensor_preserves_injective_linearMap _ (N e s 0)))
    (J (S.alpha_natural_left v B i) (S.alpha_natural_left m B i) (S.alpha_natural_left v B (i + 1)) (b C (c n) x i) (z i) (b C (c n) x _) (z _)
      (E (rTensor_exact _ (h 0).1 (s 0)) (rTensor_exact _ (h 1).1 (s 1)))
      (.prodMap (LinearMap.rTensor_surjective _ (s 0)) (LinearMap.rTensor_surjective _ (s 1))) (t i).1 (t i).2.1 (t i).2.2)

theorem K (y : Hypothesis1 S) : KunnethExactSeq S := by
  intro A B C F v m n e f c s
  have ⟨_, h⟩ := S.sixTermExact e
  have ⟨_, t⟩ := S.sixTermExact (S.exact_lTensor n e)
  have a := T y A C n c
  have b := T y A F n f
  have j i := J (S.alpha_natural_right A v i) (S.alpha_natural_right A m i) (S.alpha_natural_right A v (i + 1)) (a i) (b i) (a _) (b _)
      (E (lTensor_exact _ (h i).1 (s i)) (lTensor_exact _ (h _).1 (s _)))
      (.prodMap (LinearMap.lTensor_surjective _ (s i)) (LinearMap.lTensor_surjective _ (s _))) (t i).1 (t i).2.1 (t i).2.2
  choose β g using fun i => (j i).2
  exact ⟨β, fun i => ⟨(j i).1, g i⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_269088.main := by
  refine fun S => ⟨⟨fun y A B n f i => ?_, fun t A D B g a d f h i => ?_⟩, K⟩
  · have ⟨C, F, v, m, e, _, _, x, c, s⟩ := S.free_resolution B
    have ⟨β, g⟩ := K y A B C F v m n e x c s
    have ⟨_, h⟩ := S.sixTermExact e
    have l j : Module.Flat ℤ (S.K B j) := have := f j; inferInstance
    exact Z' (.prodMap (LinearMap.lTensor_injective_of_exact_of_flat _ (s _) _ (N e s _) (h _).1 _) (LinearMap.lTensor_injective_of_exact_of_flat _ (s _) _ (N e s _) (h _).1 _)) ⟨(g i).1, β i, (g i).2⟩
  · have k j : Module.IsTorsionFree ℤ (S.K B j) := have := f j; inferInstance
    exact (W g B h i (t A B a k i)).2 (t D B d k i)
