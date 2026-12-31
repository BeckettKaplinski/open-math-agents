import OMAStatements.S_mo_272565
-- Over ULift (ZMod 2): C = dg algebra of 2x2 matrices with d = [E, -] (contractible), D = 0x0 matrices, M = 1x2 row vectors.
-- All complexes are m x n matrices graded by i - j, so one lemma of each kind covers all of them.
open OMA.S_mo_272565 CategoryTheory Matrix

universe u
abbrev K := ULift.{u} (ZMod 2)
abbrev X (m n : ℕ) := Matrix (Fin m) (Fin n) K.{u}
variable {m n k : ℕ} {p q : ℤ}

def E (n) : X.{u} n n := fun i j => if i.1 = 1 ∧ j.1 = 0 then 1 else 0

lemma t (a : X.{u} m n) : a + a = 0 := by
  ext i j : 1
  exact (by decide : ∀ k : K.{u}, k + k = 0) _

lemma sg (p) (x : X.{u} m n) : sign p • x = x := by
  obtain h | h := Int.units_eq_one_or p.negOnePow <;> simp [sign, h, neg_eq_of_add_eq_zero_left (t x)]

def S (m n) (p : ℤ) : Submodule K.{u} (X.{u} m n) where
  carrier := {a | ∀ i j, (i.1 - j.1 : ℤ) ≠ p → a i j = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

lemma g {a : X.{u} m n} {b : X.{u} n k} (h : a ∈ S m n p) (h' : b ∈ S n k q) : a * b ∈ S m k (p + q) := by
  intro i j e
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases f : (i.1 - k.1 : ℤ) = p
  · simp [h' k j (by omega)]
  · simp [h i k f]

lemma I : DirectSum.IsInternal (S.{u} m n) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun p => Submodule.disjoint_def.2 fun x h k => ?_, top_unique fun x _ => ?_⟩
  · ext i j : 1
    by_cases e : (i.1 - j.1 : ℤ) = p
    · exact (iSup₂_le fun q f x (h : x ∈ S m n q) => h i j (by grind) : _ ≤ LinearMap.ker (entryLinearMap K K i j)) k
    · exact h i j e
  · rw [matrix_eq_sum_single x]
    exact sum_mem fun i _ => sum_mem fun j _ => Submodule.mem_iSup_of_mem (i.1 - j.1) fun _ _ _ => by
      simp [single_apply]
      grind

def δ : X.{u} m n →ₗ[K.{u}] X.{u} m n := mulLeftLinearMap _ _ (E m) + mulRightLinearMap _ _ (E n)

lemma e (n) : E.{u} n * E n = 0 := by
  ext i j : 1
  exact (Finset.sum_eq_zero fun k _ => by simp [E]; omega : ∑ k, E n i k * E n k j = 0)

lemma ed (a : X.{u} m n) : δ (δ a) = 0 := by
  simp [δ, Matrix.mul_add, Matrix.add_mul]
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc a, e, ← Matrix.mul_assoc]
  simp [t]

abbrev G (m n : ℕ) : GradedComplex K.{u} where
  V := .of _ (X.{u} m n)
  piece := S m n
  grading := I
  d := δ
  d_grade h := by
    have e n : E n ∈ S.{u} n n 1 := fun i j h => if_neg (by omega)
    exact add_mem (add_comm (1 : ℤ) _ ▸ g (e _) h) (g h (e _))
  d_squared := ed

lemma L (x : X.{u} m n) (f : X.{u} n n) : δ (x * f) = δ x * f + sign p • (x * δ f) := by
  have := t (x * E n * f)
  simp [sg, δ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at *
  grind

lemma ex (n) (c : ∀ a : X.{u} n n, δ ((E n)ᵀ * a) + (E n)ᵀ * δ a = a) (p) : (G.{u} n n).cochain.ExactAt p := by
  rw [← sub_add_cancel p 1]
  generalize p - 1 = p
  rw [HomologicalComplex.exactAt_iff' _ p (p+1) (p+1+1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  change ∀ x : S n n (p+1), (G n n).cochain.d (p+1) (p+1+1) x = 0 → ∃ y : S n n p, (G n n).cochain.d p (p+1) y = x
  simp only [CochainComplex.of_d]
  intro x h
  have h : δ x.1 = 0 := congrArg Subtype.val h
  exact ⟨⟨(E n)ᵀ * x.1, by simpa using g (a := (E n)ᵀ) (p := -1) (fun i j h => if_neg (by omega)) x.2⟩, Subtype.ext (by simpa [h] using c x)⟩

abbrev C (n : ℕ) : DgCat K.{u} where
  Obj := PUnit
  hom _ _ := G n n
  id _ := (1 : X n n)
  comp := mulLinearMap _
  id_grade _ i j h := Matrix.one_apply_ne (by grind)
  d_id _ := by simp [δ, t]
  comp_grade := g
  comp_id := Matrix.mul_one
  id_comp := Matrix.one_mul
  assoc := Matrix.mul_assoc
  leibniz _ _ := L ..

abbrev M (m n : ℕ) : DgModule (C.{u} n) where
  val _ := G m n
  act := mulLinearMap _
  act_grade := g
  act_id := Matrix.mul_one
  act_assoc := Matrix.mul_assoc
  leibniz _ _ := L ..

lemma z (x y : X.{u} m 0) : x = y := Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272565.main) := by
  intro h
  obtain ⟨g, e⟩ := (h.1 _ (C 2) (C 0) ⟨id, fun _ _ => ⟨0, fun _ => zero_mem _, by simp⟩, fun _ => z .., fun _ _ => z ..⟩ (fun _ _ _ => rfl)
    (fun _ _ => ⟨fun n => (quasiIsoAt_iff_exactAt _ _ (ex 2 (by decide +kernel) n)).2 (ex 0 (by decide +kernel) n)⟩)
    (M 1 2) (M 1 2) (M 1 0) ⟨fun _ => 0, fun _ => zero_mem _, fun _ _ => z ..⟩
    ⟨fun _ _ => z .., fun d W b => ⟨⟨0, fun _ _ _ => zero_mem _⟩, fun a x g => by rw [z g 0]; simp, fun l h => Subtype.ext (LinearMap.ext fun x => by rw [z x 0]; simp)⟩⟩ 0).1
    ⟨fun _ => .id, by simp, fun _ _ => rfl⟩ (fun a x => sub_eq_zero.2 (sg ..).symm)
    ⟨⟨fun _ => 0, fun _ => zero_mem _, fun _ _ => z ..⟩, fun _ _ => z ..⟩
  let v : X 1 2 := !![1, 0]
  let P : X 2 2 := !![1, 0; 0, 0]
  have a := g.act (a := ⟨⟩) (b := ⟨⟩) v P
  have e := e ⟨⟩ v
  change g.lin _ (v * P) = g.lin _ v * P at a
  change δ (g.lin _ v) - sign _ • g.lin _ (δ v) = v at e
  rw [show δ v = 0 by decide +kernel, map_zero, smul_zero, sub_zero] at e
  rw [show v * P = v by decide +kernel] at a
  exact (by decide +kernel : ∀ y : X 1 2, y = y * P → δ y ≠ v) _ a e
