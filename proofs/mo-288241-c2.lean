import OMAStatements.S_mo_288241_c2

open OMA.S_mo_288241_c2
open SimpleGraph

private def makeProduct {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (a : V ≃ V) (b : W ≃ W)
    (h : ∀ x x' y y', x ≠ x' → y ≠ y' →
      ((X.Adj (a x) (a x') ↔ Y.Adj (b y) (b y')) ↔ (X.Adj x x' ↔ Y.Adj y y'))) :
    modularProduct X Y ≃g modularProduct X Y where
  toEquiv := a.prodCongr b
  map_rel_iff' := by
    intro p q
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    exact ⟨fun ⟨u,v,w⟩ => ⟨fun e => u (congrArg a e), fun e => v (congrArg b e),
      (h _ _ _ _ (fun e => u (congrArg a e)) (fun e => v (congrArg b e))).1 w⟩,
      fun ⟨u,v,w⟩ => ⟨fun e => u (a.injective e), fun e => v (b.injective e),
      (h _ _ _ _ u v).2 w⟩⟩

private def antiproduct {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (a : X ≃g Xᶜ) (b : Y ≃g Yᶜ) :
    modularProduct X Y ≃g modularProduct X Y :=
  makeProduct a.toEquiv b.toEquiv (by
    intro x x' y y' hx hy
    have ha := a.map_rel_iff (a := x) (b := x')
    have hb := b.map_rel_iff (a := y) (b := y')
    change (a x ≠ a x' ∧ ¬ X.Adj (a x) (a x')) ↔ X.Adj x x' at ha
    change (b y ≠ b y' ∧ ¬ Y.Adj (b y) (b y')) ↔ Y.Adj y y' at hb
    have da : a x ≠ a x' := fun e => hx (a.injective e)
    have db : b y ≠ b y' := fun e => hy (b.injective e)
    change ((X.Adj (a x) (a x') ↔ Y.Adj (b y) (b y')) ↔ _)
    tauto)

private theorem antiObstruction {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    [Nonempty W] (hx : ∃ x x' : V, x ≠ x') (a : X ≃g Xᶜ) (b : Y ≃g Yᶜ) :
    ¬ onlySimple X Y := by
  intro h
  obtain ⟨s, _, hs⟩ := h (antiproduct a b)
  obtain ⟨x,x',hne⟩ := hx
  have he (v : V) : a v = s v := congrArg Prod.fst (hs v (Classical.choice ‹Nonempty W›))
  have ha := a.map_rel_iff (a := x) (b := x')
  change (a x ≠ a x' ∧ ¬ X.Adj (a x) (a x')) ↔ X.Adj x x' at ha
  have da : a x ≠ a x' := fun e => hne (a.injective e)
  have ha' : (¬ X.Adj (a x) (a x')) ↔ X.Adj x x' :=
    ⟨fun h => ha.mp ⟨da,h⟩, fun h => (ha.mpr h).2⟩
  rw [he, he, s.map_rel_iff] at ha'
  tauto

private theorem classify {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (hx : ∃ x x' : V, x ≠ x') (hy : ∃ y y' : W, y ≠ y')
    (sep : separated X Y) :
    onlySimple X Y ↔ ¬ (Nonempty (X ≃g Xᶜ) ∧ Nonempty (Y ≃g Yᶜ)) := by
  classical
  obtain ⟨x₀,x₁,dx⟩ := hx
  obtain ⟨y₀,y₁,dy⟩ := hy
  haveI : Nonempty W := ⟨y₀⟩
  constructor
  · rintro h ⟨⟨a⟩,⟨b⟩⟩
    exact antiObstruction ⟨x₀,x₁,dx⟩ a b h
  · intro no φ
    have counts (p q : V × W) :
        countCommon (modularProduct X Y) p q =
          countCommon (modularProduct X Y) (φ p) (φ q) :=
      Nat.card_congr {
        toFun := fun z => ⟨φ z, φ.map_rel_iff.mpr z.2.1, φ.map_rel_iff.mpr z.2.2⟩
        invFun := fun z => ⟨φ.symm z, by simpa using φ.symm.map_rel_iff.mpr z.2.1,
          by simpa using φ.symm.map_rel_iff.mpr z.2.2⟩
        left_inv := fun z => Subtype.ext (φ.symm_apply_apply z)
        right_inv := fun z => Subtype.ext (φ.apply_symm_apply z) }
    have coord (p q : V × W) (hn : ¬ (modularProduct X Y).Adj p q) :
        (p.1 = q.1 ↔ (φ p).1 = (φ q).1) ∧ (p.2 = q.2 ↔ (φ p).2 = (φ q).2) := by
      by_cases e : p = q
      · subst q
        simp
      · exact sep p q (φ p) (φ q) e (φ.injective.ne e) hn
          (fun h => hn (φ.map_rel_iff.mp h)) (counts p q)
    let a : V → V := fun x => (φ (x,y₀)).1
    let b : W → W := fun y => (φ (x₀,y)).2
    have shape (x y) : φ (x,y) = (a x,b y) :=
      Prod.ext ((coord (x,y) (x,y₀) (fun h => h.1 rfl)).1.mp rfl)
        ((coord (x,y) (x₀,y) (fun h => h.2.1 rfl)).2.mp rfl)
    let α := Equiv.ofBijective a ⟨fun x x' h =>
      (coord (x,y₀) (x',y₀) (fun h => h.2.1 rfl)).1.mpr h, fun u => by
        obtain ⟨⟨x,y⟩,e⟩ := φ.surjective (u,y₀)
        exact ⟨x, congrArg Prod.fst ((shape x y).symm.trans e)⟩⟩
    let β := Equiv.ofBijective b ⟨fun y y' h =>
      (coord (x₀,y) (x₀,y') (fun h => h.1 rfl)).2.mpr h, fun v => by
        obtain ⟨⟨x,y⟩,e⟩ := φ.surjective (x₀,v)
        exact ⟨y, congrArg Prod.snd ((shape x y).symm.trans e)⟩⟩
    have rel (x x' y y') (ex : x ≠ x') (ey : y ≠ y') :
        ((X.Adj (α x) (α x') ↔ Y.Adj (β y) (β y')) ↔
          (X.Adj x x' ↔ Y.Adj y y')) := by
      have h := φ.map_rel_iff (a := (x,y)) (b := (x',y'))
      rw [shape, shape] at h
      change (α x ≠ α x' ∧ β y ≠ β y' ∧ (X.Adj (α x) (α x') ↔ Y.Adj (β y) (β y'))) ↔
        (x ≠ x' ∧ y ≠ y' ∧ (X.Adj x x' ↔ Y.Adj y y')) at h
      have da : α x ≠ α x' := fun e => ex (α.injective e)
      have db : β y ≠ β y' := fun e => ey (β.injective e)
      exact ⟨fun r => (h.mp ⟨da,db,r⟩).2.2, fun r => (h.mpr ⟨ex,ey,r⟩).2.2⟩
    by_cases keep : X.Adj (α x₀) (α x₁) ↔ X.Adj x₀ x₁
    · have kb y y' (e : y ≠ y') : Y.Adj (β y) (β y') ↔ Y.Adj y y' := by
        have := rel x₀ x₁ y y' dx e
        tauto
      have ka x x' (e : x ≠ x') : X.Adj (α x) (α x') ↔ X.Adj x x' := by
        have := rel x x' y₀ y₁ e dy
        have := kb y₀ y₁ dy
        tauto
      refine ⟨⟨α, ?_⟩, ⟨β, ?_⟩, ?_⟩
      · intro x x'
        change X.Adj (α x) (α x') ↔ X.Adj x x'
        by_cases e : x = x'
        · subst x'; simp
        · exact ka x x' e
      · intro y y'
        change Y.Adj (β y) (β y') ↔ Y.Adj y y'
        by_cases e : y = y'
        · subst y'; simp
        · exact kb y y' e
      · exact shape
    · exfalso
      apply no
      have kb y y' (e : y ≠ y') : ¬ Y.Adj (β y) (β y') ↔ Y.Adj y y' := by
        have := rel x₀ x₁ y y' dx e
        tauto
      have ka x x' (e : x ≠ x') : ¬ X.Adj (α x) (α x') ↔ X.Adj x x' := by
        have := rel x x' y₀ y₁ e dy
        have := kb y₀ y₁ dy
        tauto
      refine ⟨⟨⟨α, ?_⟩⟩, ⟨⟨β, ?_⟩⟩⟩
      · intro x x'
        change (α x ≠ α x' ∧ ¬ X.Adj (α x) (α x')) ↔ X.Adj x x'
        by_cases e : x = x'
        · subst x'; simp
        · exact ⟨fun h => (ka x x' e).mp h.2,
            fun h => ⟨fun eq => e (α.injective eq), (ka x x' e).mpr h⟩⟩
      · intro y y'
        change (β y ≠ β y' ∧ ¬ Y.Adj (β y) (β y')) ↔ Y.Adj y y'
        by_cases e : y = y'
        · subst y'; simp
        · exact ⟨fun h => (kb y y' e).mp h.2,
            fun h => ⟨fun eq => e (β.injective eq), (kb y y' e).mpr h⟩⟩

private def path4 : SimpleGraph (Fin 4) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val
  symm := by constructor; intro x y h; exact h.symm
  loopless := by constructor; intro x h; have := x.isLt; omega

private def cycle5 : SimpleGraph (Fin 5) where
  Adj x y := (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val
  symm := by constructor; intro x y h; exact h.symm
  loopless := by constructor; intro x h; have := x.isLt; omega

private def pathAnti : path4 ≃g path4ᶜ where
  toEquiv := {
    toFun := ![1,3,0,2]
    invFun := ![2,0,3,1]
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ ¬ path4.Adj _ _) ↔ path4.Adj x y
    unfold path4
    fin_cases x <;> fin_cases y <;> decide

private def cycleAnti : cycle5 ≃g cycle5ᶜ where
  toEquiv := {
    toFun := fun x => 2 * x
    invFun := fun x => 3 * x
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }
  map_rel_iff' := by
    intro x y
    change (2 * x ≠ 2 * y ∧ ¬ cycle5.Adj (2 * x) (2 * y)) ↔ cycle5.Adj x y
    unfold cycle5
    fin_cases x <;> fin_cases y <;> decide

private theorem chainConnected {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (adj : ∀ (x y : Fin (n + 1)), x.val + 1 = y.val → G.Adj x y) : G.Connected := by
  apply (connected_iff_exists_forall_reachable (G := G)).mpr
  refine ⟨0, ?_⟩
  intro x
  induction x using Fin.induction with
  | zero => exact .refl _
  | succ x ih => exact ih.trans (adj _ _ rfl).reachable

theorem OMA.solution : type_of% @OMA.S_mo_288241_c2.main := by
  constructor
  · intro n m X Y hn hm _ sep
    exact classify ⟨⟨0, by omega⟩,⟨1, by omega⟩,by intro e; have := congrArg Fin.val e; contradiction⟩
      ⟨⟨0, by omega⟩,⟨1, by omega⟩,by intro e; have := congrArg Fin.val e; contradiction⟩ sep
  · have hp : path4.Connected := chainConnected path4 (by
      intro x y e
      change _ ∨ _
      exact Or.inl e)
    have hc : cycle5.Connected := chainConnected cycle5 (by
      intro x y e
      change (x.val + 1) % 5 = y.val ∨ _
      exact Or.inl (by rw [e, Nat.mod_eq_of_lt y.isLt]))
    have diff {G : SimpleGraph (Fin 5)} : IsEmpty (path4 ≃g G) :=
      ⟨fun f => by have := Fintype.card_congr f.toEquiv; simp at this⟩
    exact ⟨path4, cycle5, ⟨hp,hc,pathAnti.connected_iff.mp hp,cycleAnti.connected_iff.mp hc,
      diff,diff⟩, antiObstruction ⟨0,1,by decide⟩ pathAnti cycleAnti⟩
