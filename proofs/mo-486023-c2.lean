import OMAStatements.S_mo_486023_c2

open CategoryTheory OMA.S_mo_486023_c2

namespace BethProof

variable {T : CategoryTheory.Monad (Type)}

/- 按所有给定求值的公共核取商。指标可以比载体大，无需假设大乘积存在。 -/
private theorem joint {A : T.Algebra} {I : Type*} {B : I → T.Algebra}
    (f : ∀ i, A ⟶ B i) :
    ∃ (Q : T.Algebra) (q : A ⟶ Q) (d : ∀ i, Q ⟶ B i),
      Function.Surjective q.f ∧ (∀ i, q ≫ d i = f i) ∧
      (∀ x y : Q.A, (∀ i, (d i).f x = (d i).f y) → x = y) := by
  let R : Setoid A.A :=
    { r := fun x y => ∀ i, (f i).f x = (f i).f y
      iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm,
        fun h k i => (h i).trans (k i)⟩ }
  let U := Quotient R
  let q : A.A ⟶ U := ↾(Quotient.mk R)
  let r : U ⟶ A.A := ↾Quotient.out
  let d (i : I) := r ≫ (f i).f
  have qd (i : I) : q ≫ d i = (f i).f := by
    apply ConcreteCategory.hom_ext
    intro x
    have h : R.r (r (q x)) x := Quotient.exact (Quotient.out_eq (q x))
    exact h i
  have sep (x y : U) (h : ∀ i, d i x = d i y) : x = y := by
    have e : q (r x) = q (r y) := Quotient.sound h
    exact (Quotient.out_eq x).symm.trans (e.trans (Quotient.out_eq y))
  have cancel {V : Type} (g k : V ⟶ U) (h : ∀ i, g ≫ d i = k ≫ d i) : g = k := by
    apply ConcreteCategory.hom_ext
    intro x
    exact sep _ _ fun i => ConcreteCategory.congr_hom (h i) x
  let a := T.map r ≫ A.a ≫ q
  have dh (i : I) : T.map (d i) ≫ (B i).a = a ≫ d i := by
    unfold a
    rw [Category.assoc, Category.assoc, qd, ← (f i).h, ← Category.assoc,
      ← T.map_comp]
  let Q : T.Algebra :=
    { A := U
      a := a
      unit := by
        apply cancel
        intro i
        rw [Category.assoc, ← dh, ← T.η.naturality_assoc, (B i).unit]
        rfl
      assoc := by
        apply cancel
        intro i
        rw [Category.assoc _ a, Category.assoc (T.map a) a, ← dh,
          ← T.μ.naturality_assoc, (B i).assoc]
        change T.map (T.map (d i)) ≫ T.map (B i).a ≫ (B i).a =
          T.map a ≫ T.map (d i) ≫ (B i).a
        rw [← Category.assoc, ← T.map_comp, dh, T.map_comp, Category.assoc, dh] }
  have qh : T.map q ≫ a = A.a ≫ q := by
    apply cancel
    intro i
    rw [Category.assoc, ← dh, ← Category.assoc, ← T.map_comp, qd, (f i).h,
      Category.assoc, qd]
  refine ⟨Q, ⟨q, qh⟩, fun i => ⟨d i, dh i⟩, ?_, fun i =>
    CategoryTheory.Monad.Algebra.Hom.ext (qd i), sep⟩
  exact fun x => ⟨r x, Quotient.out_eq x⟩

private theorem onto [CategoryTheory.Balanced T.Algebra] {A B : T.Algebra}
    (f : A ⟶ B) [Epi f] : Function.Surjective f.f := by
  obtain ⟨Q, q, d, sur, fac, sep⟩ := joint (B := fun _ : Unit => B) (fun _ => f)
  have mi : Mono (d ()).f := (mono_iff_injective _).2 fun x y h =>
    sep x y fun | () => h
  have : Mono (d ()) := T.algebra_mono_of_mono _
  have : Epi (d ()) := epi_of_epi_fac (fac ())
  have := isIso_of_mono_of_epi (d ())
  have : IsIso (d ()).f := T.forget.map_isIso (d ())
  rw [← fac ()]
  exact ((isIso_iff_bijective _).mp (by infer_instance : IsIso (d ()).f)).2.comp sur

private theorem gen_ext {X : Type} {A : T.Algebra} (v w : T.free.obj X ⟶ A)
    (h : ∀ x, v.f (T.η.app X x) = w.f (T.η.app X x)) : v = w := by
  apply (T.adj.homEquiv X A).injective
  apply ConcreteCategory.hom_ext
  exact h

private theorem forward [CategoryTheory.Balanced T.Algebra] : EquationalBeth T := by
  intro X P i E hyp
  let I := Σ A : T.Algebra, {v : T.free.obj X ⟶ A // Solves E v}
  obtain ⟨Q, q, d, sur, fac, sep⟩ :=
    joint (A := T.free.obj X) (B := fun j : I => j.1) (fun j => j.2.val)
  have ev (j : I) (t : T.obj X) : (d j).f (q.f t) = j.2.val.f t :=
    congrArg (fun k => k.f t) (fac j)
  have sol {A : T.Algebra} (g : Q ⟶ A) : Solves E (q ≫ g) := by
    intro s t e
    apply congrArg (fun z => g.f z)
    apply sep
    intro j
    exact (ev j s).trans ((j.2.property s t e).trans (ev j t).symm)
  let u := T.free.map i ≫ q
  have eq : Epi q := T.algebra_epi_of_epi q (h := (epi_iff_surjective _).2 sur)
  have : Epi u := by
    constructor
    intro A g k h
    apply (cancel_epi q).mp
    apply gen_ext
    apply hyp A _ _ (sol g) (sol k)
    intro p
    have e : T.map i (T.η.app P p) = T.η.app X (i p) :=
      (ConcreteCategory.congr_hom (T.η.naturality i) p).symm
    rw [← e]
    exact congrArg (fun l => l.f (T.η.app P p)) h
  intro x
  obtain ⟨t, ht⟩ := onto u (q.f (T.η.app X x))
  refine ⟨t, ?_⟩
  intro A v hv
  let j : I := ⟨A, v, hv⟩
  exact (ev j _).symm.trans ((congrArg (fun z => (d j).f z) ht.symm).trans (ev j _))

/- 以 B 的所有元素为变量，记录在 B 中成立的全部项等式。 -/
private def diagram (B : T.Algebra) (s t : T.obj B.A) : Prop := B.a s = B.a t

private theorem unit_eval (B : T.Algebra) (x : B.A) :
    B.a (T.η.app B.A x) = x := ConcreteCategory.congr_hom B.unit x

private def descend {B C : T.Algebra} (v : T.free.obj B.A ⟶ C)
    (hv : Solves (diagram B) v) : B ⟶ C where
  f := T.η.app B.A ≫ v.f
  h := by
    have e : T.map (T.η.app B.A ≫ v.f) ≫ C.a = v.f :=
      by
        erw [T.map_comp, Category.assoc, v.h]
        change T.map (T.η.app B.A) ≫ T.μ.app B.A ≫ v.f = v.f
        erw [T.right_unit_assoc]
    rw [e]
    apply ConcreteCategory.hom_ext
    intro t
    exact hv t _ (unit_eval B (B.a t)).symm

private theorem backward (beth : EquationalBeth T) : CategoryTheory.Balanced T.Algebra := by
  constructor
  intro A B f m e
  have unq : ∀ (C : T.Algebra) (v w : T.free.obj B.A ⟶ C),
      Solves (diagram B) v → Solves (diagram B) w →
      (∀ p, v.f (T.η.app B.A (f.f p)) = w.f (T.η.app B.A (f.f p))) →
      ∀ x, v.f (T.η.app B.A x) = w.f (T.η.app B.A x) := by
    intro C v w hv hw h x
    have eq : descend v hv = descend w hw := by
      apply (cancel_epi f).mp
      apply CategoryTheory.Monad.Algebra.Hom.ext
      apply ConcreteCategory.hom_ext
      exact h
    exact congrArg (fun k => k.f x) eq
  have mono : Mono f.f := T.forget.map_mono f
  refine @CategoryTheory.Monad.algebra_iso_of_iso _ _ T A B f ?_
  apply (isIso_iff_bijective _).2
  refine ⟨(mono_iff_injective _).1 mono, ?_⟩
  intro x
  obtain ⟨t, ht⟩ := beth B.A A.A f.f (diagram B) unq x
  let v : T.free.obj B.A ⟶ B := ⟨B.a, B.assoc.symm⟩
  have hx : B.a (T.η.app B.A x) = B.a (T.map f.f t) :=
    ht B v (fun _ _ h => h)
  exact ⟨A.a t, (ConcreteCategory.congr_hom f.h t).symm.trans
    (hx.symm.trans (unit_eval B x))⟩

end BethProof

theorem OMA.solution : type_of% @OMA.S_mo_486023_c2.main := by
  intro T _
  exact ⟨fun _ => BethProof.forward, BethProof.backward⟩
