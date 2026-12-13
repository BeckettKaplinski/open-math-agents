import OMAReductions.R_opg_cores_of_cayley_graphs_R1

namespace OMA.R_opg_cores_of_cayley_graphs_R1_H2_R1

open OMA.S_opg_cores_of_cayley_graphs
open OMA.R_opg_cores_of_cayley_graphs_R1 (vec_sub_eq_add cay_adj_iff bijective_hom_has_inv)

/-!
A test on the vertex set of the core. Label a binary coordinate by each
vertex, with the coordinate at the origin acting trivially. Reading a
translated copy of the coordinate vectors gives a graph automorphism.
After undoing that automorphism, the values on pairs define a commutative
loop in which every element squares to the origin.

An associative loop gives the desired coordinates directly. A failure of
the inverse law produces a nonidentity automorphism fixing two points.
If the inverse law always holds, failure of associativity produces one
fixing the four points of a subsystem of order four.
-/

variable {V : Type} {G : SimpleGraph V}

private theorem coordinates [Fintype V] (j : ℕ) (hc : Fintype.card V = 2 ^ j)
    (o : V) (m : V → V → V)
    (h0 : ∀ x, m o x = x) (hs : ∀ x, m x x = o)
    (hcmm : ∀ x y, m x y = m y x)
    (ha : ∀ x y z, m (m x y) z = m x (m y z))
    (ht : ∀ x y z, G.Adj (m x y) (m x z) ↔ G.Adj y z) :
    ∃ T : Set (Fin j → ZMod 2), Nonempty (G ≃g cay j T) := by
  let : Zero V := ⟨o⟩
  let : Add V := ⟨m⟩
  let : Neg V := ⟨id⟩
  let : AddCommGroup V :=
    { add := m
      zero := o
      neg := id
      add_assoc := ha
      add_comm := hcmm
      zero_add := h0
      add_zero := fun x => (hcmm x o).trans (h0 x)
      neg_add_cancel := hs
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let : Module (ZMod 2) V := AddCommGroup.zmodModule (n := 2)
    (fun x => by rw [two_smul]; exact hs x)
  have hr : Module.finrank (ZMod 2) V = j := by
    apply Nat.pow_right_injective (a := 2) le_rfl
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    simpa using h.symm.trans hc
  let e := (Module.finBasisOfFinrankEq (ZMod 2) V hr).equivFun
  refine ⟨{a | G.Adj o (e.symm a)}, ⟨{ toEquiv := e.toEquiv, map_rel_iff' := ?_ }⟩⟩
  intro x y
  change (cay j _).Adj (e x) (e y) ↔ G.Adj x y
  rw [cay_adj_iff, vec_sub_eq_add, ← map_add]
  change (e x ≠ e y ∧ G.Adj o (e.symm (e (x + y)))) ↔ _
  rw [e.symm_apply_apply]
  have h := ht x x y
  rw [hs] at h
  exact ⟨fun p => h.mp p.2, fun p => ⟨e.injective.ne p.ne, h.mpr p⟩⟩

section

variable [DecidableEq V]

private def unitVec (x : V) : V → ZMod 2 := Pi.single x 1

/-- The translated coordinate frames all act by graph automorphisms. -/
private structure Frame (G : SimpleGraph V) (o : V) where
  read : (V → ZMod 2) → V
  base : ∀ x, read (unitVec x) = x
  skip : ∀ s, read (s + unitVec o) = read s
  row : (V → ZMod 2) → (G ≃g G)
  eval : ∀ s x, row s x = read (s + unitVec x)

variable {o : V}

private def Frame.mul (f : Frame G o) (s : V → ZMod 2) (x y : V) : V :=
  (f.row s).symm (f.row (s + unitVec x) y)

private theorem Frame.comm (f : Frame G o) (s : V → ZMod 2) (x y : V) :
    f.mul s x y = f.mul s y x := by
  unfold Frame.mul
  rw [f.eval, f.eval, add_right_comm]

private theorem Frame.sq (f : Frame G o) (s : V → ZMod 2) (x : V) :
    f.mul s x x = o := by
  have h : unitVec x + unitVec x = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize unitVec x i = a
    fin_cases a <;> decide
  apply (f.row s).injective
  unfold Frame.mul
  rw [RelIso.apply_symm_apply, f.eval, f.eval s o, f.skip, add_assoc, h, add_zero]

private theorem Frame.identity (f : Frame G o) (s : V → ZMod 2) (x : V) :
    f.mul s o x = x := by
  unfold Frame.mul
  rw [f.eval, add_right_comm, f.skip, ← f.eval, RelIso.symm_apply_apply]

private def Frame.left (f : Frame G o) (s : V → ZMod 2) (x : V) : G ≃g G :=
  (f.row (s + unitVec x)).trans (f.row s).symm

private theorem Frame.shift (f : Frame G o) (s : V → ZMod 2) (x y z : V) :
    G.Adj (f.mul s x y) (f.mul s x z) ↔ G.Adj y z :=
  (f.left s x).map_rel_iff

end

private theorem asIso [Fintype V] (p : G →g G) (hp : Function.Bijective p) :
    ∃ e : G ≃g G, ∀ x, e x = p x := by
  obtain ⟨q, _, hq⟩ := bijective_hom_has_inv p hp
  have hleft (x : V) : q (p x) = x := congrArg (fun a : G →g G => a x) hq
  refine ⟨{ toEquiv := Equiv.ofBijective p hp, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro x y
  change G.Adj (p x) (p y) ↔ _
  refine ⟨fun h => ?_, fun h => p.map_rel h⟩
  simpa only [hleft] using q.map_rel h

/-- Each binary mask is sent to the sum of the selected core vertices
in the host. Translation by that sum followed by retraction acts on
the core by an automorphism, since every endomorphism is bijective. -/
private theorem buildFrame {r : ℕ} {S : Set (Fin r → ZMod 2)}
    (ρ : cay r S →g cay r S) [Fintype (Set.range ρ)] [DecidableEq (Set.range ρ)]
    (hid : ∀ x, ρ (ρ x) = ρ x) (hz : ρ 0 = 0)
    (hcore : ∀ p : (cay r S).induce (Set.range ρ) →g (cay r S).induce (Set.range ρ),
      Function.Bijective p) :
    Nonempty (Frame ((cay r S).induce (Set.range ρ)) ⟨0, 0, hz⟩) := by
  let W := Set.range ρ
  let H := (cay r S).induce W
  let o : W := ⟨0, 0, hz⟩
  let L (s : W → ZMod 2) : Fin r → ZMod 2 := ∑ v : W, s v • v.val
  have hu (s : W → ZMod 2) (x : W) : L (s + unitVec x) = L s + x.val := by
    simp [L, unitVec, Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul]
  let R (s : W → ZMod 2) : W := ⟨ρ (L s), L s, rfl⟩
  let p (s : W → ZMod 2) : H →g H :=
    { toFun := fun v => ⟨ρ (L s + v.val), _, rfl⟩
      map_rel' := by
        intro x y h
        apply ρ.map_rel
        change (cay r S).Adj x.val y.val at h
        simpa only [cay_adj_iff, ne_eq, add_right_inj, add_sub_add_left_eq_sub] using h }
  choose e he using fun s => asIso (p s) (hcore (p s))
  refine ⟨⟨R, ?_, ?_, e, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change ρ (L (unitVec x)) = x.val
    have h := hu 0 x
    have hL : L 0 = 0 := by simp [L]
    rw [zero_add, hL, zero_add] at h
    rw [h]
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, hid]
  · intro s
    apply Subtype.ext
    change ρ (L (s + unitVec o)) = ρ (L s)
    rw [hu, show o.val = 0 from rfl, add_zero]
  · intro s x
    rw [he]
    apply Subtype.ext
    change ρ (L s + x.val) = ρ (L (s + unitVec x))
    rw [hu]

section
variable [DecidableEq V] {o : V} (f : Frame G o)

/-- Failure of the inverse law gives a square fixing the origin and
the multiplier, yet moving another vertex. -/
private def SquareWitness (s : V → ZMod 2) : Prop :=
  ∃ (x y : V) (a : G ≃g G), x ≠ o ∧ a o = o ∧ a x = x ∧ a y ≠ y ∧
    ∀ w, a w = f.mul s x (f.mul s x w)

/-- The defect between two successive translations and the translation
by the product fixes a whole four-point subsystem. -/
private def FourWitness (s : V → ZMod 2) : Prop :=
  ∃ (x y z w : V) (a : G ≃g G),
    x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ z ≠ o ∧ z ≠ x ∧ z ≠ y ∧ z = f.mul s x y ∧
    a o = o ∧ a x = x ∧ a y = y ∧ a z = z ∧ a w ≠ w ∧
    ∀ u, f.mul s z (a u) = f.mul s x (f.mul s y u)

private theorem square_obstruction (s : V → ZMod 2)
    (h : ¬ ∀ x y, f.mul s x (f.mul s x y) = y) : SquareWitness f s := by
  push Not at h
  obtain ⟨x, y, h⟩ := h
  have hx : x ≠ o := by
    intro he
    rw [he, f.identity, f.identity] at h
    exact h rfl
  have hxo : f.mul s x o = x := (f.comm s x o).trans (f.identity s x)
  refine ⟨x, y, (f.left s x).trans (f.left s x), hx, ?_, ?_, h, fun _ => rfl⟩
  · change f.mul s x (f.mul s x o) = o
    rw [hxo, f.sq]
  · change f.mul s x (f.mul s x x) = x
    rw [f.sq, hxo]

private theorem four_obstruction (s : V → ZMod 2)
    (hi : ∀ x y, f.mul s x (f.mul s x y) = y)
    (h : ¬ ∀ x y w, f.mul s (f.mul s x y) w = f.mul s x (f.mul s y w)) :
    FourWitness f s := by
  push Not at h
  obtain ⟨x, y, w, h⟩ := h
  have hr (u : V) : f.mul s u o = u := (f.comm s u o).trans (f.identity s u)
  have hx : x ≠ o := by
    rintro rfl
    exact h (by rw [f.identity, f.identity])
  have hy : y ≠ o := by
    rintro rfl
    exact h (by rw [hr, f.identity])
  have hxy : x ≠ y := by
    rintro rfl
    exact h (by rw [f.sq, f.identity, hi])
  let z := f.mul s x y
  have hxz : f.mul s x z = y := hi x y
  have hyz : f.mul s y z = x := by
    unfold z
    rw [f.comm s x y, hi]
  have hzo : z ≠ o := fun he => hxy ((hr x).symm.trans ((congrArg (f.mul s x) he.symm).trans hxz))
  have hzx : z ≠ x := fun he => hy (hxz.symm.trans (by rw [he, f.sq]))
  have hzy : z ≠ y := fun he => hx (hyz.symm.trans (by rw [he, f.sq]))
  let a := ((f.left s y).trans (f.left s x)).trans (f.left s z).symm
  have ha (u : V) : f.mul s z (a u) = f.mul s x (f.mul s y u) :=
    (f.left s z).apply_symm_apply (f.mul s x (f.mul s y u))
  have fix (u : V) (hu : f.mul s x (f.mul s y u) = f.mul s z u) : a u = u :=
    (f.left s z).injective ((ha u).trans hu)
  refine ⟨x, y, z, w, a, hx, hy, hxy, hzo, hzx, hzy, rfl,
    fix o ?_, fix x ?_, fix y ?_, fix z ?_, ?_, ha⟩
  · rw [hr, hr]
  · rw [f.comm s y x, f.comm s z x]
  · rw [f.sq, hr, f.comm s z y, hyz]
  · rw [hyz, f.sq, f.sq]
  · intro he
    exact h (by have hw := ha w; rw [he] at hw; exact hw)

end

/-- Every translated frame has a left translation whose square moves a vertex. -/
def H1 : Prop :=
  ∀ (j : ℕ), 6 ≤ j → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = 2 ^ j → (∀ p : G →g G, Function.Bijective p) →
    ∀ (o : V) (read : (V → ZMod 2) → V) (row : (V → ZMod 2) → (G ≃g G)),
    (∀ x, read (Pi.single x 1) = x) →
    (∀ s, read (s + Pi.single o 1) = read s) →
    (∀ s x, row s x = read (s + Pi.single x 1)) →
    let m (s : V → ZMod 2) (x y : V) := (row s).symm (row (s + Pi.single x 1) y)
    (∀ s, ∃ (x y : V) (a : G ≃g G), x ≠ o ∧ a o = o ∧ a x = x ∧ a y ≠ y ∧
      ∀ w, a w = m s x (m s x w)) →
    ∃ T : Set (Fin j → ZMod 2), Nonempty (G ≃g cay j T)

/-- A translated frame gives a Steiner loop, but its translation
defect moves a vertex while fixing a subsystem of order four. -/
def H2 : Prop :=
  ∀ (j : ℕ), 6 ≤ j → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = 2 ^ j → (∀ p : G →g G, Function.Bijective p) →
    ∀ (o : V) (read : (V → ZMod 2) → V) (row : (V → ZMod 2) → (G ≃g G)),
    (∀ x, read (Pi.single x 1) = x) →
    (∀ s, read (s + Pi.single o 1) = read s) →
    (∀ s x, row s x = read (s + Pi.single x 1)) →
    let m (s : V → ZMod 2) (x y : V) := (row s).symm (row (s + Pi.single x 1) y)
    ∀ s, (∀ x y, m s x (m s x y) = y) →
    (∃ (x y z w : V) (a : G ≃g G),
      x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ z ≠ o ∧ z ≠ x ∧ z ≠ y ∧ z = m s x y ∧
      a o = o ∧ a x = x ∧ a y = y ∧ a z = z ∧ a w ≠ w ∧
      ∀ u, m s z (a u) = m s x (m s y u)) →
    ∃ T : Set (Fin j → ZMod 2), Nonempty (G ≃g cay j T)

theorem main : H1 → H2 → OMA.R_opg_cores_of_cayley_graphs_R1.H2 := by
  classical
  intro h1 h2 r j S hj _ _ _ ρ _ hid hz hc hcore
  obtain ⟨f⟩ := buildFrame ρ hid hz hcore
  by_cases h : ∃ s, ∀ x y, f.mul s x (f.mul s x y) = y
  · obtain ⟨s, hi⟩ := h
    by_cases ha : ∀ x y w, f.mul s (f.mul s x y) w = f.mul s x (f.mul s y w)
    · exact coordinates j hc _ (f.mul s) (f.identity s) (f.sq s) (f.comm s) ha (f.shift s)
    · exact h2 j hj _ _ hc hcore _ f.read f.row f.base f.skip f.eval
        s hi (four_obstruction f s hi ha)
  · exact h1 j hj _ _ hc hcore _ f.read f.row f.base f.skip f.eval
        (fun s => square_obstruction f s (fun hi => h ⟨s, hi⟩))

end OMA.R_opg_cores_of_cayley_graphs_R1_H2_R1
