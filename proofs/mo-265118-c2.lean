import OMAStatements.S_mo_265118_c2

open OMA.S_mo_265118_c2

theorem OMA.solution : type_of% @OMA.S_mo_265118_c2.main := by
  intro k n G hG C D
  have hd (x y : Word (Fin n)) :
      distance (doubleWord x) (doubleWord y) = 2 * distance x y := by
    simp [distance, Fintype.sum_prod_type, doubleWord, two_mul]
    rfl
  have diag (y : D) (p : Bool × Fin n) : y.val (false, p.2) = y.val p := by
    obtain ⟨a, ha⟩ := y.property
    rw [← ha]
    rfl
  let e : C ≃ₗ[ZMod 2] D :=
    { toFun := fun x => ⟨doubleWord x.val, by
        obtain ⟨a, ha⟩ := x.property
        exact ⟨a, by rw [← ha]; rfl⟩⟩
      invFun := fun y => ⟨fun j => y.val (false, j), by
        obtain ⟨a, ha⟩ := y.property
        exact ⟨a, by rw [← ha]; rfl⟩⟩
      left_inv := fun x => by rfl
      right_inv := fun y => Subtype.ext (funext (diag y))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have prod (z : Word (Bool × Fin n)) :
      recoverable D z ↔ ∃ x, recoverable C x ∧ z = doubleWord x := by
    constructor
    · rintro ⟨m, hm, w, hw⟩
      refine ⟨fun j => z (false, j), ⟨m, hm, fun t => e.symm (w t),
        fun j => hw (false, j)⟩, ?_⟩
      funext p
      change z p = z (false, p.2)
      rw [← hw, ← hw]
      exact Finset.prod_congr rfl fun t _ => (diag (w t) p).symm
    · rintro ⟨x, ⟨m, hm, w, hw⟩, rfl⟩
      exact ⟨m, hm, fun t => e (w t), fun p => hw p.2⟩
  refine ⟨?_, ⟨e, fun _ => rfl, fun x y => hd x.val y.val⟩, prod, ?_⟩
  · intro a b hab
    exact hG (funext fun j => congrFun hab (false, j))
  · intro i hi
    refine ⟨(prod _).mpr ⟨_, hi, rfl⟩, ?_⟩
    change distance (doubleWord (Pi.single i 1)) (doubleWord (0 : Word (Fin n))) = 2
    rw [hd]
    have one : distance (Pi.single i 1) (0 : Word (Fin n)) = 1 := by
      unfold distance
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    rw [one]
