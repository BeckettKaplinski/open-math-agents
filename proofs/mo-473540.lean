import OMAStatements.S_mo_473540

open CategoryTheory OMA.S_mo_473540

theorem OMA.solution : type_of% @OMA.S_mo_473540.main := by
  let M : Base := Discrete.mk ()
  let F : Fiber := SingleObj.star _
  constructor
  · haveI : Subsingleton Classes := by
      refine ⟨fun x y => ?_⟩
      induction x using Quot.inductionOn with
      | _ X =>
        induction y using Quot.inductionOn with
        | _ Y =>
          exact Quot.sound ⟨eqToIso (Subsingleton.elim X Y)⟩
    refine ⟨M, ⟨NatIso.ofComponents (fun X => ?_) (fun {_ Y} _ => ?_)⟩⟩
    · change Classes ≅ (X.unop ⟶ M)
      let h : X.unop ⟶ M := eqToHom (Subsingleton.elim _ _)
      exact Equiv.toIso
        { toFun := fun _ => h
          invFun := fun _ => Quot.mk _ F
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
    · haveI : Subsingleton ((yoneda.obj M).obj Y) := by
        change Subsingleton (Y.unop ⟶ M)
        infer_instance
      apply ConcreteCategory.hom_ext
      intro x
      apply Subsingleton.elim
  · rintro ⟨E, ⟨i⟩⟩
    let e : Unit ≃ Multiplicative (ZMod 2) := (i.app (Opposite.op E)).toEquiv
    have h : (Multiplicative.ofAdd (0 : ZMod 2)) = Multiplicative.ofAdd 1 :=
      e.symm.injective (Subsingleton.elim _ _)
    have hz : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h
    exact (by decide : (0 : ZMod 2) ≠ 1) hz
