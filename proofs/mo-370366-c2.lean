import OMAStatements.S_mo_370366_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cca644da71e2998a953caab01ee8ecc875c8bd42/proofs/mo-370366-c2.lean
-- Apache-2.0. Adapted from @yhay81's proof, retaining its component representatives.
-- Modified by @scottypotty62-sketch with OpenAI Codex. Erases simple cycles
-- during path construction and proves naturality at once for whole paths.
-- Problem: https://mathoverflow.net/questions/370366

open CategoryTheory OMA.S_mo_370366_c2

namespace OMA.P_mo_370366_c2

universe v x
variable {Q : Type v} [Quiver.{x} Q] {C : Type*} [Category* C] (R : Paths Q ⥤ C)

lemma comp {i j k : Q} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    R.map (p.comp q) = R.map p ≫ R.map q := R.map_comp p q

/-- With trivial transport on simple cycles, each path has the same transport
as a path with no repeated vertices. This does not require reverse arrows. -/
lemma erase (h : ∀ (i : Q) (p : Quiver.Path i i), IsSimpleCycle p → R.map p = 𝟙 (R.obj i))
    {i j : Q} (p : Quiver.Path i j) :
    ∃ q : Quiver.Path i j, q.vertices.Nodup ∧ R.map p = R.map q := by
  induction p with
  | nil => exact ⟨.nil, by simp, rfl⟩
  | @cons b c p e ih =>
    obtain ⟨q, hn, hm⟩ := ih
    have step : R.map (p.cons e) = R.map (q.cons e) := by
      change R.map (p.comp e.toPath) = R.map (q.comp e.toPath)
      rw [comp, comp, hm]
    by_cases hc : c ∈ q.vertices
    · obtain ⟨r, s, rfl⟩ := q.exists_eq_comp_of_mem_vertices hc
      have hs : c :: s.vertices.tail = s.vertices := by
        simpa only [s.vertices_head_eq] using List.cons_head_tail s.vertices_ne_nil
      rw [Quiver.Path.vertices_comp] at hn
      have ht := hn.of_append_right
      rw [← hs, ← List.singleton_append, ← List.append_assoc, r.dropLast_append_end_eq] at hn
      refine ⟨r, hn.of_append_left, step.trans ?_⟩
      change R.map (r.comp (s.cons e)) = _
      rw [comp, h c (s.cons e) ⟨by simp, ?_⟩, Category.comp_id]
      rw [Quiver.Path.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil s.vertices_ne_nil, List.nodup_append_comm,
        List.singleton_append, hs]
      exact ht
    · exact ⟨q.cons e, List.Nodup.concat hc hn, step⟩

lemma closed (h : ∀ (i : Q) (p : Quiver.Path i i), IsSimpleCycle p → R.map p = 𝟙 (R.obj i))
    (i : Q) (p : Quiver.Path i i) : R.map p = 𝟙 (R.obj i) := by
  obtain ⟨q, hq, eq⟩ := erase R h p
  rw [eq]
  cases q with
  | nil => exact R.map_id i
  | cons q e => exact ((List.nodup_concat _ _).mp hq).1 q.start_mem_vertices |>.elim

/-- A return path suffices for each path, even if the corresponding reverse
arrows need not exist. The target may be any category. -/
lemma trivialize (W : C) (g : ∀ i : Q, R.obj i ≅ W)
    (rev : ∀ {i j : Q}, Quiver.Path i j → Nonempty (Quiver.Path j i))
    (hs : ∀ (i : Q) (p : Quiver.Path i i), IsSimpleCycle p → R.map p = 𝟙 (R.obj i)) :
    Nonempty (R ≅ (Functor.const (Paths Q)).obj W) := by
  let s : Setoid Q :=
    ⟨fun i j => Nonempty (Quiver.Path i j),
      fun i => ⟨.nil⟩, fun ⟨p⟩ => rev p, fun ⟨p⟩ ⟨q⟩ => ⟨p.comp q⟩⟩
  let r (i : Q) := (Quotient.mk s i).out
  let p (i : Q) : Quiver.Path i (r i) := (s.symm (Quotient.mk_out (s := s) i)).some
  have back {a b : Q} (u : Quiver.Path a b) (v : Quiver.Path b a) :
      R.map u ≫ R.map v = 𝟙 _ := (comp R u v).symm.trans (closed R hs _ _)
  let α (i : Q) : R.obj i ≅ W :=
    (⟨R.map (p i), R.map (rev (p i)).some, back _ _, back _ _⟩ :
      R.obj i ≅ R.obj (r i)) ≪≫ g (r i)
  -- Transport to a common endpoint agrees for any two paths, by composing
  -- with a path back. Apply it directly to a whole naturality square.
  have agree {a b c : Q} (u : Quiver.Path a b) (v : Quiver.Path a c) (e : b = c) :
      R.map u ≫ (g b).hom = R.map v ≫ (g c).hom := by
    subst c
    let t := (rev u).some
    congr 1
    rw [← Category.id_comp (R.map v), ← back u t, Category.assoc, back t v, Category.comp_id]
  refine ⟨NatIso.ofComponents (F := R) (G := (Functor.const (Paths Q)).obj W) α ?_⟩
  intro i j f
  change R.map f ≫ R.map (p j) ≫ (g (r j)).hom = (α i).hom ≫ 𝟙 W
  rw [Category.comp_id, ← Category.assoc]
  let u : Quiver.Path (V := Q) i j := f
  have e : Quotient.mk s i = Quotient.mk s j := Quotient.sound ⟨u⟩
  have h := agree (u.comp (p j)) (p i) (congrArg Quotient.out e.symm)
  exact (congrArg (· ≫ (g (r j)).hom) (comp R u (p j)).symm).trans h

end OMA.P_mo_370366_c2

open OMA.P_mo_370366_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_370366_c2.main := by
  intro K _ Q _ hQ W R
  tfae_have 1 → 2 := by
    rintro ⟨φ⟩
    refine ⟨fun i => (φ.app i).toLinearEquiv.rank_eq, fun i p => ?_⟩
    apply (cancel_mono (φ.app i).hom).1
    exact (φ.hom.naturality (X := i) (Y := i) p).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  tfae_have 2 → 3 := fun h => ⟨h.1, fun i p _ => h.2 i p⟩
  tfae_have 3 → 1 := by
    rintro ⟨hr, hs⟩
    have rev : ∀ {i j : Q}, Quiver.Path i j → Nonempty (Quiver.Path j i) := by
      intro i j p
      induction p with
      | nil => exact ⟨.nil⟩
      | cons p e ih => exact ⟨(hQ.2 _ _ ⟨e⟩).some.toPath.comp ih.some⟩
    exact trivialize R W (fun i => (LinearEquiv.ofRankEq _ _ (hr i)).toModuleIso) rev hs
  tfae_finish
