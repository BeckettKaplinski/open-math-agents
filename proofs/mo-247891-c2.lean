import OMAStatements.S_mo_247891_c2

open OMA.S_mo_247891_c2

private theorem hom_eq {X Y : Type} {f g : Hom X Y}
    (h : f.run = g.run) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def fromHistory {X Y : Type} (a : History X → Y) : Hom X Y where
  run _ w i := a (segment w i)
  natural m n h w := by
    funext i
    rfl

private theorem read_segment {X Y : Type} (f : Hom X Y)
    {n : ℕ} (w : Word X n) (i : Fin n) :
    readLast f (segment w i) = f.run n w i := by
  change f.run (i.val+1) (cut i.isLt w) (Fin.last i.val) = _
  rw [f.natural]
  rfl

private theorem read_fromHistory {X Y : Type} (a : History X → Y) :
    readLast (fromHistory a) = a := by
  funext w
  rcases w with ⟨n, w⟩
  rfl

private def constantHom (X : Type) {Y : Type} (y : Y) : Hom X Y where
  run _ _ _ := y
  natural _ _ _ _ := rfl

private def firstHom : Hom Bool Bool where
  run _ w i := w ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  natural _ _ _ _ := rfl

private theorem missingEqualizer :
    ¬ HasEqualizer (identity Bool) firstHom := by
  rintro ⟨E, e, he, uniq⟩
  have flat {n : ℕ} (w : Word E n) (i : Fin n) :
      e.run n w i = e.run n w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ :=
    congrArg (fun f : Hom E Bool => f.run n w i) he
  have lifting (v : Hom Unit E) :
      compose (identity Bool) (compose e v) = compose firstHom (compose e v) := by
    apply hom_eq
    funext n w i
    exact flat (v.run n w) i
  have constEq (b : Bool) :
      compose (identity Bool) (constantHom Unit b) =
        compose firstHom (constantHom Unit b) := by
    apply hom_eq
    rfl
  obtain ⟨vFalse, hvFalse, _⟩ := uniq Unit _ (constEq false)
  obtain ⟨vTrue, hvTrue, _⟩ := uniq Unit _ (constEq true)
  let w : Word Unit 1 := fun _ => ()
  let a := vFalse.run 1 w (Fin.last 0)
  let b := vTrue.run 1 w (Fin.last 0)
  have ha : e.run 1 (fun _ => a) (Fin.last 0) = false := by
    have hw : (fun _ : Fin 1 => a) = vFalse.run 1 w := by
      funext i
      have hi : i = Fin.last 0 := Subsingleton.elim _ _
      rw [hi]
    rw [hw]
    exact congrArg (fun f : Hom Unit Bool => f.run 1 w (Fin.last 0)) hvFalse
  have hb : e.run 1 (fun _ => b) (Fin.last 0) = true := by
    have hw : (fun _ : Fin 1 => b) = vTrue.run 1 w := by
      funext i
      have hi : i = Fin.last 0 := Subsingleton.elim _ _
      rw [hi]
    rw [hw]
    exact congrArg (fun f : Hom Unit Bool => f.run 1 w (Fin.last 0)) hvTrue
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    cases ha
  let v₀ := constantHom Unit a
  let v₁ := fromHistory (fun h : History Unit => if h.1 = 0 then a else b)
  have hsame : compose e v₀ = compose e v₁ := by
    apply hom_eq
    funext n x i
    change e.run n (v₀.run n x) i = e.run n (v₁.run n x) i
    rw [flat (v₀.run n x) i, flat (v₁.run n x) i]
    let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    change (compose e v₀).run n x j = (compose e v₁).run n x j
    rw [← read_segment (compose e v₀), ← read_segment (compose e v₁)]
    change e.run 1 (fun _ => a) (Fin.last 0) =
      e.run 1 (fun k => if k.val = 0 then a else b) (Fin.last 0)
    have hw : (fun k : Fin 1 => if k.val = 0 then a else b) = fun _ => a := by
      funext k
      have hk : k = Fin.last 0 := Subsingleton.elim _ _
      subst k
      rfl
    rw [hw]
  obtain ⟨v, _, hv⟩ := uniq Unit _ (lifting v₀)
  have heq : v₀ = v₁ := (hv v₀ rfl).trans (hv v₁ hsame.symm).symm
  exact hab (congrArg (fun f : Hom Unit E => f.run 2 (fun _ => ()) (Fin.last 1)) heq)

theorem OMA.solution : type_of% @OMA.S_mo_247891_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, identity Bool, firstHom, missingEqualizer⟩
  · intro X Y
    constructor
    · intro f g h
      apply hom_eq
      funext n w i
      rw [← read_segment f, h, read_segment]
    · intro a
      exact ⟨fromHistory a, read_fromHistory a⟩
  · intro X
    rfl
  · intro X Y Z f g
    funext w
    have hw : (fun i => readLast f (segment w.2 i)) = f.run (w.1+1) w.2 :=
      funext (read_segment f w.2)
    change g.run (w.1+1) (f.run (w.1+1) w.2) (Fin.last w.1) =
      g.run (w.1+1) (fun i => readLast f (segment w.2 i)) (Fin.last w.1)
    rw [hw]
  · refine ⟨Unit, fun X => ⟨constantHom X (), trivial, ?_⟩⟩
    intro f _
    apply hom_eq
    funext n w i
    exact Subsingleton.elim _ _
  · intro X Y
    let p : Hom (X × Y) X := ⟨fun _ w i => (w i).1, by intros; rfl⟩
    let q : Hom (X × Y) Y := ⟨fun _ w i => (w i).2, by intros; rfl⟩
    refine ⟨X × Y, p, q, fun T => ⟨?_, ?_⟩⟩
    · intro u v h
      apply hom_eq
      funext n w i
      exact Prod.ext
        (congrArg (fun s : Hom T X × Hom T Y => s.1.run n w i) h)
        (congrArg (fun s : Hom T X × Hom T Y => s.2.run n w i) h)
    · rintro ⟨f, g⟩
      let u : Hom T (X × Y) :=
        ⟨fun n w i => (f.run n w i, g.run n w i), by
          intro m n h w
          funext i
          rw [f.natural, g.natural]
          rfl⟩
      exact ⟨u, Prod.ext (hom_eq rfl) (hom_eq rfl)⟩
