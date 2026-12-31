import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R1

/-!
A balanced bipartite graph from the action of involutions on a finite ball.
For each colour we interchange a word and the word with that colour
prepended, provided the first letters differ and the length bound permits it.
This is the finite permutation method for separating reduced words.
The diameter of the ball need not bound the girth of the permutation graph.
-/

open SimpleGraph

namespace ColourBall

variable {g k m : ℕ}

private abbrev Ball (g k : ℕ) := {w : List (Fin k) // w.length ≤ g}
private abbrev Labels (g k : ℕ) := Equiv.Perm (Ball g k)
private abbrev Vert (m : ℕ) := Fin m ⊕ Fin m

private def root (g k : ℕ) : Ball g k := ⟨[], Nat.zero_le g⟩

private def toggle (g : ℕ) (i : Fin k) (w : List (Fin k)) : List (Fin k) :=
  if w.head? = some i then
    if w.tail.head? = some i then w else w.tail
  else if w.length < g then i :: w else w

private theorem short (i : Fin k) (w : Ball g k) :
    (toggle g i w.val).length ≤ g := by
  have h := w.property
  unfold toggle
  split
  · split
    · exact h
    simp only [List.length_tail]
    omega
  split
  · simp only [List.length_cons]
    omega
  exact h

private theorem twice (i : Fin k) (w : Ball g k) :
    toggle g i (toggle g i w.val) = w.val := by
  obtain ⟨w,hw⟩ := w
  change toggle g i (toggle g i w) = w
  by_cases h : w.head? = some i
  · cases w with
    | nil => simp at h
    | cons a u =>
      have ha : a = i := by simpa using h
      subst a
      have ht : u.length < g := by rw [List.length_cons] at hw; omega
      by_cases hu : u.head? = some i <;> simp [toggle, hu, ht]
  by_cases l : w.length < g <;> simp [toggle, h, l]

private def turn (g : ℕ) (i : Fin k) : Labels g k :=
  ⟨fun w => ⟨toggle g i w.val, short i w⟩, fun w => ⟨toggle g i w.val, short i w⟩,
    fun w => Subtype.ext (twice i w), fun w => Subtype.ext (twice i w)⟩

private theorem push (i : Fin k) (w : Ball g k)
    (h : w.val.head? ≠ some i) (l : w.val.length < g) :
    (turn g i w).val = i :: w.val := by
  change toggle g i w.val = _
  simp [toggle, h, l]

variable (e : Fin m ≃ Labels g k)

private def step (i : Fin k) (x : Fin m) : Fin m :=
  e.symm ((e x).trans (turn g i))

private theorem cancel (i : Fin k) (x : Fin m) : step e i (step e i x) = x := by
  apply e.injective
  simp only [step, Equiv.apply_symm_apply]
  ext w : 1
  exact (turn g i).left_inv (e x w)

private def jump (i : Fin k) : Vert m → Vert m
  | .inl a => .inr (step e i a)
  | .inr a => .inl (step e i a)

private theorem back (i : Fin k) (a : Vert m) : jump e i (jump e i a) = a := by
  cases a <;> simp only [jump, cancel]

private def box : SimpleGraph (Vert m) where
  Adj a b := ∃ i, b = jump e i a
  symm := ⟨by
    rintro a b ⟨i,rfl⟩
    exact ⟨i,(back e i a).symm⟩⟩
  loopless := ⟨by
    rintro a ⟨i,h⟩
    cases a <;> cases h⟩

private def label : Vert m → Labels g k
  | .inl a => e a
  | .inr a => e a

private theorem changeLabel (i : Fin k) (x : Vert m) (p : Ball g k) :
    label e (jump e i x) p = turn g i (label e x p) := by
  cases x <;> simp only [label, jump, step, Equiv.apply_symm_apply, Equiv.trans_apply]

-- A trail never immediately traverses the same edge in reverse.
-- Acting from its end back to its start therefore pushes one colour per step.
private theorem readTrail {a z : Vert m} (w : (box e).Walk a z)
    (hw : w.IsTrail) (hl : w.length ≤ g) :
    let t := label e a ((label e z).symm (root g k))
    t.val.length = w.length ∧
      ∀ i, t.val.head? = some i → s(a, jump e i a) ∈ w.edges := by
  induction w with
  | nil =>
    simp [root]
  | @cons a b z h w ih =>
    obtain ⟨ht,hn⟩ := (Walk.isTrail_cons h w).mp hw
    rw [Walk.length_cons] at hl
    obtain ⟨len,top⟩ := ih ht (by omega)
    obtain ⟨i,hi⟩ := h
    have ha : a = jump e i b := by rw [hi,back]
    let p := (label e z).symm (root g k)
    have hne : (label e b p).val.head? ≠ some i := by
      intro hh
      have hmem := top i hh
      rw [← ha, Sym2.eq_swap] at hmem
      exact hn hmem
    have eq : (label e a p).val = i :: (label e b p).val := by
      have hlb : (label e b p).val.length < g := by rw [show (label e b p).val.length = w.length from len]; omega
      rw [ha, changeLabel]
      exact push i _ hne hlb
    change (label e a p).val.length = _ ∧ ∀ j, (label e a p).val.head? = some j → _
    rw [eq, List.length_cons]
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro j hh
    have ij : i = j := by simpa using hh
    subst j
    change s(a, jump e i a) ∈ s(a,b) :: w.edges
    exact List.mem_cons.mpr (Or.inl (congrArg (fun v => s(a,v)) hi.symm))

private theorem large : (g : ℕ∞) < (box e).egirth := by
  refine lt_of_lt_of_le (b := ((g+1 : ℕ) : ℕ∞))
    (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)) (le_egirth.mpr ?_)
  intro a w hc
  apply ENat.natCast_le_natCast.mpr
  by_contra h
  have hh := (readTrail e w hc.isTrail (by omega)).1
  have hz : w.length = 0 := by simpa only [Equiv.apply_symm_apply, root, List.length_nil] using hh.symm
  exact hc.not_nil (Walk.length_eq_zero_iff.mp hz)

private theorem distinct (hg : 0 < g) (x : Fin m) :
    Function.Injective (fun i => step e i x) := by
  intro i j h
  have ht := congrArg (fun z => (e z ((e x).symm (root g k))).val) h
  change (e (step e i x) _).val = (e (step e j x) _).val at ht
  simp only [step, Equiv.apply_symm_apply, Equiv.trans_apply] at ht
  rw [push i _ (by simp [root]) hg, push j _ (by simp [root]) hg] at ht
  exact (List.cons.inj ht).1

private theorem count (hg : 0 < g) : m * k ≤ (box e).edgeSet.ncard := by
  let f : Fin m × Fin k → (box e).edgeSet := fun p =>
    ⟨s(Sum.inl p.1, Sum.inr (step e p.2 p.1)), ((box e).mem_edgeSet).mpr ⟨p.2,rfl⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have ht : s((.inl x : Vert m), .inr (step e i x)) =
        s((.inl y : Vert m), .inr (step e j y)) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp ht with ⟨h₁,h₂⟩|⟨h₁,_⟩
    · have hxy := Sum.inl.inj h₁
      subst y
      exact Prod.ext rfl (distinct e hg x (Sum.inr.inj h₂))
    cases h₁
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem exists_box (g k : ℕ) (hg : 0 < g) :
    ∃ m : ℕ, 0 < m ∧ ∃ F : SimpleGraph (Fin m ⊕ Fin m),
      (∀ a b : Fin m, ¬ F.Adj (.inl a) (.inl b) ∧ ¬ F.Adj (.inr a) (.inr b)) ∧
      (k : ℝ) ≤ 2 * (F.edgeSet.ncard : ℝ) / (Fintype.card (Fin m ⊕ Fin m) : ℝ) ∧
      (g : ℕ∞) < F.egirth := by
  classical
  let _ : Fintype (Ball g k) := (List.finite_length_le (Fin k) g).fintype
  let m := Fintype.card (Labels g k)
  let e : Fin m ≃ Labels g k := (Fintype.equivFin _).symm
  have hm : 0 < m := Fintype.card_pos
  refine ⟨m,hm,box e,?_,?_,large e⟩
  · intro a b
    constructor <;> rintro ⟨i,h⟩ <;> cases h
  rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  apply (le_div_iff₀ (by positivity)).mpr
  have hc : (m:ℝ) * k ≤ (box e).edgeSet.ncard := by exact_mod_cast count e hg
  calc
    _ = 2 * ((m:ℝ) * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

end ColourBall

theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R1.H1 := by
  intro g k hg _
  exact ColourBall.exists_box g k (by omega)
