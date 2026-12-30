import OMAStatements.S_mo_391406_c2

-- Upstream: lefttosolve statements/mo-391406-c2.lean (declaration OMA.S_mo_391406_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof. The counterexample (17 faces, hemi-cube vertex figure) is the one of chalu72's review
-- #377626: a least face, two vertices lying below every other proper face, above them the faces
-- of the hemi-cube (4 vertices, 6 edges, 3 squares; the graph K₄ and its three 4-cycles) shifted
-- up one rank, and a greatest face. It satisfies (P1)–(P4). The (vertex, greatest face) entry of
-- A·B at t = 1 is the alternating face count 1 - 4 + 6 - 3 + 1 = 1 of the vertex figure, not 0.
-- The order axioms, the grading and the diamond condition are decided on `Fin 17` (bit masks);
-- strong connectedness uses a decided certificate: in each section every face but one root is
-- joined inside the section, in one or two incidences, to a face of smaller potential.

namespace W50mo391406

/-- Faces of the counterexample, numbered `0, …, 16`: `0` least face; `1, 2` the two vertices;
`3 … 6` the edges (the hemi-cube's vertices `0 … 3`); `7 … 12` the 2-faces (the hemi-cube's
edges `01, 02, 03, 12, 13, 23`); `13 … 15` the facets (the hemi-cube's squares, the 4-cycles of
`K₄` missing `{01, 23}`, `{02, 13}`, `{03, 12}`); `16` the greatest face.
Bit `i` of `mask j` is set iff face `i` lies below face `j`. -/
def mask : Fin 17 → ℕ :=
  ![1, 3, 5, 15, 23, 39, 71, 159, 303, 591, 1079, 2135, 4199, 12159, 22271, 39423, 131071]

/-- `grade ℕ` (rank + 1). -/
def gr : Fin 17 → ℕ := ![0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5]

def leB (x y : Fin 17) : Bool := (mask y).testBit x.val
def ltB (x y : Fin 17) : Bool := leB x y && !leB y x
def inS (a b x : Fin 17) : Bool := ltB a x && ltB x b
def comp (x y : Fin 17) : Bool := leB x y || leB y x

theorem leB_refl : ∀ x : Fin 17, leB x x = true := by decide
theorem leB_trans : ∀ x y z : Fin 17, leB x y = true → leB y z = true → leB x z = true := by
  decide
theorem leB_antisymm : ∀ x y : Fin 17, leB x y = true → leB y x = true → x = y := by decide

/-- The counterexample as a type. -/
def P : Type := Fin 17

instance : DecidableEq P := inferInstanceAs (DecidableEq (Fin 17))
instance : Fintype P := inferInstanceAs (Fintype (Fin 17))

instance : PartialOrder P where
  le x y := leB x y = true
  lt x y := ltB x y = true
  le_refl := leB_refl
  le_trans := leB_trans
  le_antisymm := leB_antisymm
  lt_iff_le_not_ge x y := by
    show ltB x y = true ↔ leB x y = true ∧ ¬ leB y x = true
    simp [ltB]

instance : DecidableLE P := fun x y => inferInstanceAs (Decidable (leB x y = true))

instance : BoundedOrder P where
  top := (16 : Fin 17)
  le_top := by
    show ∀ x : Fin 17, leB x 16 = true
    decide
  bot := (0 : Fin 17)
  bot_le := by
    show ∀ x : Fin 17, leB 0 x = true
    decide

theorem gr_strictMono : ∀ x y : Fin 17, ltB x y = true → gr x < gr y := by decide

theorem gr_cov : ∀ x y : Fin 17, ltB x y = true →
    (∀ c : Fin 17, ltB x c = true → ltB c y = false) → gr x + 1 = gr y := by decide

theorem gr_min : ∀ x : Fin 17, leB x 0 = true → gr x = 0 := by decide

instance : GradeMinOrder ℕ P where
  grade := gr
  grade_strictMono := fun x y h => gr_strictMono x y h
  covBy_grade := by
    intro x y h
    rw [Nat.covBy_iff_add_one_eq]
    refine gr_cov x y h.1 (fun c hc => ?_)
    have := h.2 (c := c) hc
    cases hcy : ltB c y
    · rfl
    · exact absurd hcy this
  isMin_grade := by
    intro x hx
    have hb : leB 0 x = true := (show ∀ y : Fin 17, leB 0 y = true by decide) x
    have h0 : gr x = 0 := gr_min x (hx (b := (0 : Fin 17)) hb)
    intro b _
    show gr x ≤ b
    omega

open OMA.S_mo_391406_c2 in
theorem diamond_check : ∀ a b : Fin 17, ltB a b = true → gr b = gr a + 2 →
    ((Finset.univ : Finset (Fin 17)).filter (fun c => inS a b c = true)).card = 2 := by
  decide

theorem diamond : OMA.S_mo_391406_c2.Diamond P := by
  intro a b hab hg
  show Set.ncard {c : Fin 17 | ltB a c = true ∧ ltB c b = true} = 2
  rw [show {c : Fin 17 | ltB a c = true ∧ ltB c b = true} =
      ↑((Finset.univ : Finset (Fin 17)).filter (fun c => inS a b c = true)) by
    ext c; simp [inS], Set.ncard_coe_finset]
  exact diamond_check a b hab hg

/-- A potential on the faces (found by a search), and the faces listed by increasing potential. -/
def pot : Fin 17 → ℕ := ![14, 11, 2, 10, 8, 0, 15, 4, 3, 7, 1, 16, 9, 5, 6, 13, 12]
def ord : List (Fin 17) := [5, 10, 2, 8, 7, 13, 14, 9, 4, 12, 3, 1, 16, 15, 0, 6, 11]

/-- The root of a section: its face of least potential. -/
def root (a b : Fin 17) : Fin 17 := (ord.find? (inS a b)).getD 0

/-- Certificate: in every section of rank at least 2, every face other than the root is joined
by one or two incidences inside the section to a face of smaller potential. -/
theorem sc_check : ∀ a b x : Fin 17, gr a + 3 ≤ gr b → inS a b x = true →
    x = root a b ∨ ∃ z : Fin 17, pot z < pot x ∧ inS a b z = true ∧
      (comp x z = true ∨ ∃ w : Fin 17, inS a b w = true ∧ comp x w = true ∧ comp w z = true) := by
  decide

def rel (a b : P) : P → P → Prop := fun u v => a < u ∧ u < b ∧ a < v ∧ v < b ∧ (u ≤ v ∨ v ≤ u)

theorem sc : OMA.S_mo_391406_c2.StronglyConnected P := by
  intro a b hg x y hax hxb hay hyb
  have step : ∀ u v : Fin 17, inS a b u = true → inS a b v = true → comp u v = true →
      Relation.ReflTransGen (rel a b) u v := by
    intro u v hu hv huv
    apply Relation.ReflTransGen.single
    simp only [inS, Bool.and_eq_true] at hu hv
    simp only [comp, Bool.or_eq_true] at huv
    exact ⟨hu.1, hu.2, hv.1, hv.2, huv⟩
  have toRoot : ∀ n : ℕ, ∀ u : Fin 17, pot u = n → inS a b u = true →
      Relation.ReflTransGen (rel a b) u (root a b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hin
      rcases sc_check a b u hg hin with h | ⟨z, hz, hzin, hc⟩
      · rw [← h]; exact Relation.ReflTransGen.refl
      · have ihz := ih (pot z) (by rw [← hu]; exact hz) z rfl hzin
        rcases hc with hc | ⟨w, hw, h1, h2⟩
        · exact (step u z hin hzin hc).trans ihz
        · exact ((step u w hin hw h1).trans (step w z hw hzin h2)).trans ihz
  have hx : inS a b x = true := by simp only [inS, Bool.and_eq_true]; exact ⟨hax, hxb⟩
  have hy : inS a b y = true := by simp only [inS, Bool.and_eq_true]; exact ⟨hay, hyb⟩
  have hsymm : ∀ u v, rel a b u v → rel a b v u :=
    fun u v h => ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
  have hrev : ∀ u v, Relation.ReflTransGen (rel a b) u v → Relation.ReflTransGen (rel a b) v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hcd ih => exact (Relation.ReflTransGen.single (hsymm _ _ hcd)).trans ih
  exact (toRoot _ x rfl hx).trans (hrev _ _ (toRoot _ y rfl hy))

/-- The entry (vertex `1`, greatest face) of `A * B` at `t = 1` is the alternating face count
`1 - 4 + 6 - 3 + 1 = 1` of the vertex figure, a hemi-cube. -/
theorem entry : (OMA.S_mo_391406_c2.codimMatrix (1 : ℤ) P *
    OMA.S_mo_391406_c2.oddNegated (1 : ℤ) P) ⟨(1 : Fin 17), (by decide : (1 : Fin 17) ≠ 0)⟩ ⟨(16 : Fin 17), (by decide : (16 : Fin 17) ≠ 0)⟩
    = 1 := by
  rw [Matrix.mul_apply]
  decide

end W50mo391406

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391406_c2.main) := by
  intro h
  have hm := (h ℤ 1 W50mo391406.P W50mo391406.sc W50mo391406.diamond).1
  have e := congrFun (congrFun hm ⟨(1 : Fin 17), (by decide : (1 : Fin 17) ≠ 0)⟩) ⟨(16 : Fin 17), (by decide : (16 : Fin 17) ≠ 0)⟩
  rw [W50mo391406.entry, Matrix.one_apply_ne (fun h => absurd (congrArg Subtype.val h) (by decide : (1 : Fin 17) ≠ 16))] at e
  exact one_ne_zero e

