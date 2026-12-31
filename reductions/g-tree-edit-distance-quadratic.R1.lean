import OMAStatements.S_g_tree_edit_distance_quadratic

-- Credit: @iKzN
/-!
Use preorder indices as left endpoints of subtree intervals.
A chain consists of pairs of disjoint subtrees in the same order on both sides.
At a pair of matched nodes the available region consists of their strict descendants.
One extra cell represents the entire input, so either ordinary root can be deleted.
The value in a cell excludes its own match. Each matched pair saves one edit,
plus another if its labels agree, relative to deleting and inserting everything.

H1 concerns all attainable scores, not only optima. H2 keeps the original RAM,
encoding and time quantifiers. The number of valid cells is quadratic.
Computing their chain maxima efficiently is the remaining algorithmic question.
-/

namespace OMA.R_g_tree_edit_distance_quadratic_R1

open OMA.S_g_tree_edit_distance_quadratic Finset
open scoped Classical

/-- Decompose or glue the score of a partial edit mapping at its outermost pairs. -/
def H1 : Prop :=
  ∀ T U : LTree,
    let top := (T.size, U.size)
    let valid := fun x : ℕ × ℕ => x.1 < T.size ∧ x.2 < U.size
    let inside := fun p x : ℕ × ℕ =>
      p = top ∨ (T.isAnc p.1 x.1 ∧ U.isAnc p.2 x.2)
    let before := fun x y : ℕ × ℕ =>
      x.1 < y.1 ∧ x.2 < y.2 ∧ ¬ T.isAnc x.1 y.1 ∧ ¬ U.isAnc x.2 y.2
    let chain := fun p (A : Finset (ℕ × ℕ)) =>
      (∀ x ∈ A, valid x ∧ inside p x) ∧
      (A : Set (ℕ × ℕ)).Pairwise (fun x y => before x y ∨ before y x)
    let gain := fun x : ℕ × ℕ => if T.labelAt x.1 = U.labelAt x.2 then 2 else (1 : ℕ)
    let att := fun p z =>
      ∃ M : Finset (ℕ × ℕ), IsTaiMapping T U M ∧ (∀ x ∈ M, inside p x) ∧
        ∑ x ∈ M, gain x = z
    ∀ p z, att p z ↔
      ∃ (A : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℕ), chain p A ∧
        (∀ x ∈ A, att x (b x)) ∧ ∑ x ∈ A, (gain x + b x) = z

/-- Evaluate the chain recurrence within the stated bound. Only the final
distance must be returned. The other cells are mathematical specifications. -/
def H2 : Prop :=
  ∃ (prog : RAM) (w : ℕ), ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ T U : LTree,
      (∀ p ∈ T.preorder, p.1 < T.size + U.size) →
      (∀ p ∈ U.preorder, p.1 < T.size + U.size) →
      let top := (T.size, U.size)
      let valid := fun x : ℕ × ℕ => x.1 < T.size ∧ x.2 < U.size
      let inside := fun p x : ℕ × ℕ =>
        p = top ∨ (T.isAnc p.1 x.1 ∧ U.isAnc p.2 x.2)
      let before := fun x y : ℕ × ℕ =>
        x.1 < y.1 ∧ x.2 < y.2 ∧ ¬ T.isAnc x.1 y.1 ∧ ¬ U.isAnc x.2 y.2
      let chain := fun p (A : Finset (ℕ × ℕ)) =>
        (∀ x ∈ A, valid x ∧ inside p x) ∧
        (A : Set (ℕ × ℕ)).Pairwise (fun x y => before x y ∨ before y x)
      let gain := fun x : ℕ × ℕ => if T.labelAt x.1 = U.labelAt x.2 then 2 else (1 : ℕ)
      let score := fun (v : ℕ × ℕ → ℕ) (A : Finset (ℕ × ℕ)) => ∑ x ∈ A, (gain x + v x)
      let n := max T.size U.size
      ∃ (v : ℕ × ℕ → ℕ) (t : ℕ),
        (∀ p, p = top ∨ valid p →
          (∀ A, chain p A → score v A ≤ v p) ∧ (∃ A, chain p A ∧ score v A = v p)) ∧
        (t : ℝ) ≤ C * ((n + 1 : ℝ) ^ ((2 : ℝ) + ε)) ∧
        HaltsWithin prog ((n + 2)^w) (encTree T ++ encTree U) (T.size + U.size - v top) t

lemma cost_savings {T U : LTree} {M : Finset (ℕ × ℕ)} (hM : IsTaiMapping T U M) :
    mappingCost T U M +
      (∑ x ∈ M, if T.labelAt x.1 = U.labelAt x.2 then 2 else (1 : ℕ)) = T.size + U.size := by
  have ha : M.card ≤ T.size := by
    have hi : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := by
      intro x hx y hy e
      exact Prod.ext e ((hM.2.1 x hx y hy).mp e)
    have sub : M.image Prod.fst ⊆ range T.size := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (hM.1 x hx).1
    simpa only [card_image_of_injOn hi, card_range] using card_le_card sub
  have hb : M.card ≤ U.size := by
    have hi : Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := by
      intro x hx y hy e
      exact Prod.ext ((hM.2.1 x hx y hy).mpr e) e
    have sub : M.image Prod.snd ⊆ range U.size := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hM.1 x hx).2
    simpa only [card_image_of_injOn hi, card_range] using card_le_card sub
  let mismatch := fun x : ℕ × ℕ => decide (T.labelAt x.1 ≠ U.labelAt x.2) = true
  have h : (M.filter mismatch).card +
      (∑ x ∈ M, if T.labelAt x.1 = U.labelAt x.2 then 2 else (1 : ℕ)) = M.card * 2 := by
    rw [card_filter, ← sum_add_distrib]
    apply sum_const_nat
    intro x _
    by_cases eq : T.labelAt x.1 = U.labelAt x.2 <;> simp [eq]
  unfold mappingCost
  unfold mismatch at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_g_tree_edit_distance_quadratic.main := by
  intro splitScores alg
  obtain ⟨prog,w,hprog⟩ := alg
  refine ⟨prog,w,?_⟩
  intro ε hε
  obtain ⟨C,hC,h⟩ := hprog ε hε
  refine ⟨C,hC,?_⟩
  intro T U hT hU
  let top := (T.size, U.size)
  let valid := fun x : ℕ × ℕ => x.1 < T.size ∧ x.2 < U.size
  let inside := fun p x : ℕ × ℕ =>
    p = top ∨ (T.isAnc p.1 x.1 ∧ U.isAnc p.2 x.2)
  let before := fun x y : ℕ × ℕ =>
    x.1 < y.1 ∧ x.2 < y.2 ∧ ¬ T.isAnc x.1 y.1 ∧ ¬ U.isAnc x.2 y.2
  let chain := fun p (A : Finset (ℕ × ℕ)) =>
    (∀ x ∈ A, valid x ∧ inside p x) ∧
    (A : Set (ℕ × ℕ)).Pairwise (fun x y => before x y ∨ before y x)
  let gain := fun x : ℕ × ℕ => if T.labelAt x.1 = U.labelAt x.2 then 2 else (1 : ℕ)
  let att := fun p z =>
    ∃ M : Finset (ℕ × ℕ), IsTaiMapping T U M ∧ (∀ x ∈ M, inside p x) ∧
      ∑ x ∈ M, gain x = z
  let score := fun (v : ℕ × ℕ → ℕ) (A : Finset (ℕ × ℕ)) => ∑ x ∈ A, (gain x + v x)
  obtain ⟨v,t,hv,ht,halt⟩ := h T U hT hU
  have split : ∀ p z, att p z ↔
      ∃ (A : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℕ), chain p A ∧
        (∀ x ∈ A, att x (b x)) ∧ ∑ x ∈ A, (gain x + b x) = z := splitScores T U
  have cell : ∀ p, p = top ∨ valid p →
      (∀ A, chain p A → score v A ≤ v p) ∧ (∃ A, chain p A ∧ score v A = v p) := hv
  let height := fun p : ℕ × ℕ => if p = top then T.size + 1 else T.size - p.1
  have lower {p x} (hx : valid x) (hi : inside p x) : height x < height p := by
    have hn : x ≠ top := by
      rintro rfl
      exact lt_irrefl _ hx.1
    unfold height
    rw [if_neg hn]
    by_cases hpt : p = top
    · rw [if_pos hpt]
      omega
    rw [if_neg hpt]
    have hlt : p.1 < x.1 := ((Or.resolve_left hi hpt).1).1
    have := hx.1
    omega
  have opt : ∀ n : ℕ, ∀ p, height p < n → p = top ∨ valid p →
      att p (v p) ∧ ∀ z, att p z → z ≤ v p := by
    intro n
    induction n with
    | zero => intro p hp; omega
    | succ n ih =>
      intro p hp hval
      obtain ⟨upper, A, ha, heq⟩ := cell p hval
      have sub (x) (hx : valid x ∧ inside p x) :=
        ih x (by have := lower hx.1 hx.2; omega) (Or.inr hx.1)
      constructor
      · exact (split p _).mpr ⟨A,v,ha,fun x hx => (sub x (ha.1 x hx)).1,heq⟩
      · intro z hz
        obtain ⟨F,b,hF,hb,rfl⟩ := (split p z).mp hz
        apply le_trans _ (upper F hF)
        exact sum_le_sum fun x hx =>
          Nat.add_le_add_left ((sub x (hF.1 x hx)).2 _ (hb x hx)) _
  obtain ⟨⟨M,hM,_,hgain⟩,hub⟩ := opt _ top (Nat.lt_succ_self _) (Or.inl rfl)
  let costs : Set ℕ := {c | ∃ N, IsTaiMapping T U N ∧ mappingCost T U N = c}
  have hw : mappingCost T U M ∈ costs := ⟨M,hM,rfl⟩
  have hlo : sInf costs ≤ mappingCost T U M := Nat.sInf_le hw
  obtain ⟨N,hN,he⟩ := Nat.sInf_mem (show costs.Nonempty from ⟨_, hw⟩)
  have hn := hub (∑ x ∈ N, gain x) ⟨N,hN,fun _ _ => Or.inl rfl,rfl⟩
  have cost (F) (hf : IsTaiMapping T U F) :
      mappingCost T U F + (∑ x ∈ F, gain x) = T.size + U.size := cost_savings hf
  have eq : ted T U = T.size + U.size - v top := by
    change sInf costs = _
    have cM := cost M hM
    have cN := cost N hN
    omega
  refine ⟨t,ht,?_⟩
  rw [eq]
  exact halt

end OMA.R_g_tree_edit_distance_quadratic_R1
