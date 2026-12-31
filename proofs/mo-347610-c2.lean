import OMAStatements.S_mo_347610_c2

open OMA.S_mo_347610_c2
open Finset Asymptotics SimpleGraph
open Filter (atTop)

namespace ThreeColourAnalysis

variable {n : ℕ}

lemma two_spec {V : Type} [Fintype V] {H : SimpleGraph V} {b : V → Bool} :
    b ∈ two H ↔ ∀ x y, H.Adj x y → b x ≠ b y := by
  simp [two]

section Parity

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma arc_spec {H : SimpleGraph V} {e : V × V} :
    e ∈ arcs H ↔ H.Adj e.1 e.2 := by simp [arcs]

lemma arc_bound (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (arcs (residual G A)).length ≤ n ^ 2 := by
  classical
  have hsize : Fintype.card (Outside A) ≤ n := by
    simp [Outside]
  unfold arcs
  rw [length_toList]
  apply (card_filter_le _ _).trans
  rw [card_univ, Fintype.card_prod, sq]
  exact Nat.mul_le_mul hsize hsize

omit [Fintype V] in
lemma join_root (e : V × V) (t : V → V × Bool) (v : V) :
    (joinEdge e t v).1 = if (t v).1 = (t e.2).1 then (t e.1).1 else (t v).1 := by
  unfold joinEdge
  split <;> rfl

/- 不变量包括顶点可以到达自己的代表，已处理边的两端代表相等，
   以及相对颜色对图的每个合法二着色都成立。 -/
lemma table_invariant (H : SimpleGraph V) (E : List (V × V))
    (ha : ∀ e ∈ E, H.Adj e.1 e.2) :
    (∀ v, H.Reachable v (parityTable E v).1) ∧
    (∀ e ∈ E, (parityTable E e.1).1 = (parityTable E e.2).1) ∧
    (∀ b ∈ two H, ∀ v, b v = Bool.xor (parityTable E v).2 (b (parityTable E v).1)) := by
  induction E with
  | nil => simp [parityTable, Reachable.rfl]
  | cons e E ih =>
    have hadj := ha e List.mem_cons_self
    obtain ⟨hr, he, hb⟩ := ih (fun f hf => ha f (List.mem_cons_of_mem _ hf))
    let t := parityTable E
    have ht : parityTable (e :: E) = joinEdge e t := rfl
    rw [ht]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [join_root]
      split
      next h =>
        have hv : H.Reachable v (t v).1 := hr v
        rw [h] at hv
        exact hv.trans ((hr e.2).symm.trans (hadj.symm.reachable.trans (hr e.1)))
      next => exact hr v
    · intro f hf
      rw [join_root, join_root]
      rcases List.mem_cons.mp hf with rfl | hf
      · simp
      · have eq : (t f.1).1 = (t f.2).1 := he f hf
        rw [eq]
    · intro b h v
      unfold joinEdge
      split
      next hv =>
        have bv : b v = Bool.xor (t v).2 (b (t v).1) := hb b h v
        rw [hv] at bv
        have hne := two_spec.mp h e.1 e.2 hadj
        rw [hb b h e.1, hb b h e.2] at hne
        rw [bv]
        exact (show ∀ p x y a d : Bool, Bool.xor x a ≠ Bool.xor y d →
          Bool.xor p d = Bool.xor (Bool.xor p (!(Bool.xor x y))) a by decide)
          (t v).2 (t e.1).2 (t e.2).2 _ _ hne
      next => exact hb b h v

lemma passes_spec (H : SimpleGraph V) :
    passes (arcs H) (parityTable (arcs H)) = true ↔ (two H).Nonempty := by
  let t := parityTable (arcs H)
  obtain ⟨_, he, hb⟩ := table_invariant H (arcs H) (fun _ h => arc_spec.mp h)
  simp only [passes, List.all_eq_true, bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun v => (t v).2, two_spec.mpr fun x y e => h (x, y) (arc_spec.mpr e)⟩
  · rintro ⟨b, h⟩ e ha hsame
    apply two_spec.mp h _ _ (arc_spec.mp ha)
    exact (hb b h e.1).trans ((congrArg₂ Bool.xor hsame (congrArg b (he e ha))).trans
      (hb b h e.2).symm)

lemma roots_spec (H : SimpleGraph V) :
    (univ.image fun v => (parityTable (arcs H) v).1).card = Nat.card H.ConnectedComponent := by
  classical
  let t := parityTable (arcs H)
  obtain ⟨hr, he, _⟩ := table_invariant H (arcs H) (fun _ h => arc_spec.mp h)
  have hroot : ∀ x y, H.Walk x y → (t x).1 = (t y).1 := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons x y z e _ ih => exact (he (x, y) (arc_spec.mpr e)).trans ih
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (by
      intro c
      induction c using ConnectedComponent.ind with
      | _ v => exact ⟨v, rfl⟩)
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, ← card_univ]
  apply card_bij (fun v _ => H.connectedComponentMk v)
  · exact fun _ _ => mem_univ _
  · intro x hx y hy hc
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    have hab := (hr a).trans ((ConnectedComponent.eq.mp hc).trans (hr b).symm)
    exact hroot a b hab.some
  · intro c _
    induction c using ConnectedComponent.ind with
    | _ v =>
      exact ⟨(t v).1, mem_image.mpr ⟨v, mem_univ _, rfl⟩,
        ConnectedComponent.eq.mpr (hr v).symm⟩

end Parity

/- 固定一个二着色。其余二着色与它的逐点异或沿任意道路恒定，
   故恰好等价于在每个连通分量上独立选一个翻转位。 -/
lemma countTwo_spec {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    countTwo H = (two H).card := by
  classical
  simp only [countTwo, passes_spec, roots_spec]
  split
  next h =>
    obtain ⟨a, ha⟩ := h
    have ha' := two_spec.mp ha
    let flip : (H.ConnectedComponent → Bool) → ↥(two H) := fun f =>
      ⟨fun v => Bool.xor (a v) (f (H.connectedComponentMk v)), by
        apply two_spec.mpr
        intro x y e
        rw [ConnectedComponent.eq.mpr e.reachable]
        exact (show ∀ s t u : Bool, s ≠ t → Bool.xor s u ≠ Bool.xor t u by decide)
          _ _ _ (ha' x y e)⟩
    have bij : Function.Bijective flip := by
      constructor
      · intro f g hfg
        funext c
        induction c using ConnectedComponent.ind with
        | _ v =>
          exact (show ∀ s t u : Bool, Bool.xor s t = Bool.xor s u → t = u by decide)
            (a v) _ _ (congrFun (congrArg Subtype.val hfg) v)
      · rintro ⟨b, hb⟩
        let d := fun x => Bool.xor (a x) (b x)
        have constD : ∀ x y, H.Walk x y → d x = d y := by
          intro x y p
          induction p with
          | nil => rfl
          | @cons x y z e _ ih =>
            exact Eq.trans
              ((show ∀ s t u v : Bool, s ≠ t → u ≠ v → Bool.xor s u = Bool.xor t v by
                decide) _ _ _ _ (ha' x y e) (two_spec.mp hb x y e)) ih
        refine ⟨ConnectedComponent.lift d (fun x y p _ => constD x y p), ?_⟩
        apply Subtype.ext
        funext v
        change Bool.xor (a v) (d v) = b v
        exact (show ∀ s t : Bool, Bool.xor s (Bool.xor s t) = t by decide) _ _
    have : Finite H.ConnectedComponent :=
      Finite.of_surjective H.connectedComponentMk (by
        intro c
        induction c using ConnectedComponent.ind with
        | _ v => exact ⟨v, rfl⟩)
    have hcard := Nat.card_congr (Equiv.ofBijective flip bij)
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Nat.card_eq_fintype_card (α := ↥(two H)), Fintype.card_coe] at hcard
    exact hcard
  next h => rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty]

lemma small_spec (A : Finset (Fin n)) : A ∈ smallSets n ↔ A.card ≤ n / 3 := by
  simp [smallSets, mem_powersetCard]

lemma cand_spec {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} :
    A ∈ candidates G ↔ A.card ≤ n / 3 ∧ independent G A := by
  classical
  simp only [candidates, mem_filter, small_spec]

lemma proper_spec {G : SimpleGraph (Fin n)} {c : Fin n → Option Bool} :
    c ∈ colorings G ↔ ∀ x y, G.Adj x y → c x ≠ c y := by
  simp [colorings]

lemma class_none (A : Finset (Fin n)) (b : Outside A → Bool) :
    colorClass (extendTwo A b) none = A := by
  ext x
  by_cases h : x ∈ A <;> simp [colorClass, extendTwo, h]

lemma extend_spec {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {b : Outside A → Bool} :
    extendTwo A b ∈ colorings G ↔ independent G A ∧ b ∈ two (residual G A) := by
  rw [proper_spec, two_spec]
  constructor
  · intro h
    constructor
    · intro x hx y hy e
      exact h x y e (by simp [extendTwo, hx, hy])
    · intro x y e he
      exact h x.val y.val e (by simp [extendTwo, x.property, y.property, he])
  · rintro ⟨hi, hb⟩ x y e
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (hi x hx y hy e).elim
    · simp [extendTwo, hx, hy]
    · simp [extendTwo, hx, hy]
    · simpa [extendTwo, hx, hy] using hb ⟨x, hx⟩ ⟨y, hy⟩ e

open Classical in
/- 双射保留任意权重，因此可同时用于原计数和修正计数。 -/
lemma extend_sum (G : SimpleGraph (Fin n)) (w : (Fin n → Option Bool) → ℕ) :
    (∑ A ∈ candidates G, ∑ b ∈ two (residual G A), w (extendTwo A b)) =
      ∑ c ∈ colorings G, if smallClass c none then w c else 0 := by
  classical
  rw [← sum_filter, sum_sigma']
  apply sum_bij (fun p _ => extendTwo p.1 p.2)
  · rintro ⟨A, b⟩ h
    obtain ⟨hA, hb⟩ := mem_sigma.mp h
    obtain ⟨hs, hi⟩ := cand_spec.mp hA
    exact mem_filter.mpr ⟨extend_spec.mpr ⟨hi, hb⟩, by
      simpa only [smallClass, class_none] using hs⟩
  · rintro ⟨A, b⟩ _ ⟨D, d⟩ _ h
    change extendTwo A b = extendTwo D d at h
    have eq : A = D := by rw [← class_none A b, h, class_none]
    subst D
    have he : b = d := by
      funext x
      simpa [extendTwo, x.property] using congrFun h x.val
    rw [he]
  · intro c hc
    obtain ⟨hgood, hs⟩ := mem_filter.mp hc
    let A := colorClass c none
    let b : Outside A → Bool := fun x => (c x.val).getD false
    have he : extendTwo A b = c := by
      funext x
      by_cases h : x ∈ A
      · have hx : c x = none := (mem_filter.mp h).2
        simp [extendTwo, h, hx]
      · have hx : c x ≠ none := fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩)
        cases e : c x with
        | none => exact (hx e).elim
        | some s => simp [extendTwo, h, b, e]
    have hpair := (extend_spec (G := G) (A := A) (b := b)).mp (by rw [he]; exact hgood)
    exact ⟨⟨A, b⟩, mem_sigma.mpr ⟨cand_spec.mpr ⟨hs, hpair.1⟩, hpair.2⟩, he⟩
  · intros
    rfl

lemma acc_spec (f : Finset (Fin n) → ℕ) {L : List (Finset (Fin n))} (h : L.Nodup) :
    accumulate f L = (∑ A ∈ L.toFinset, f A, L.length) := by
  induction L with
  | nil => simp [accumulate]
  | cons A L ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    simp [accumulate, ih hl, sum_insert, ha]

lemma scan_spec (G : SimpleGraph (Fin n)) (L : List (Finset (Fin n))) :
    ((search G L).1 = true ↔ 0 < (rawCount G L).1) ∧
    (search G L).2 ≤ L.length ∧ ((search G L).1 = false → (search G L).2 = L.length) := by
  unfold rawCount
  induction L with
  | nil => simp [search, accumulate]
  | cons A L ih =>
    classical
    rw [search, accumulate, countTwo_spec]
    simp only [passes_spec]
    split
    next h =>
      have hp := card_pos.mpr h
      simp only [List.length_cons]
      exact ⟨iff_of_true trivial (by omega), by omega, by simp⟩
    next h =>
      simp [not_nonempty_iff_eq_empty.mp h, ih.1, ih.2.1]
      exact ih.2.2

open Classical in
lemma raw_spec (G : SimpleGraph (Fin n)) {L : List (Finset (Fin n))} (hl : enumerates G L) :
    rawCount G L = (((colorings G).filter fun c => smallClass c none).card, L.length) := by
  classical
  rw [rawCount, acc_spec _ hl.1, hl.2]
  have h := extend_sum G (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  simp only [countTwo_spec, card_filter (fun c => smallClass c none), h]

lemma classes_total (c : Fin n → Option Bool) :
    (colorClass c none).card +
      ((colorClass c (some true)).card + (colorClass c (some false)).card) = n := by
  simpa [colorClass, Fintype.sum_option, Fintype.sum_bool] using
    sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) univ c

lemma some_small (c : Fin n → Option Bool) :
    smallClass c none ∨ smallClass c (some false) ∨ smallClass c (some true) := by
  have h := classes_total c
  unfold smallClass
  omega

lemma swap_sum (G : SimpleGraph (Fin n)) (i : Option Bool) (f : (Fin n → Option Bool) → ℕ) :
    (∑ c ∈ colorings G, f c) = ∑ c ∈ colorings G, f (Equiv.swap none i ∘ c) := by
  symm
  apply sum_equiv ((Equiv.refl (Fin n)).arrowCongr (Equiv.swap none i))
  · intro c
    change c ∈ colorings G ↔ Equiv.swap none i ∘ c ∈ colorings G
    simp [proper_spec]
  · intros
    rfl

lemma swap_class (c : Fin n → Option Bool) (i j : Option Bool) :
    smallClass (Equiv.swap none i ∘ c) j ↔ smallClass c (Equiv.swap none i j) := by
  have eq : colorClass (Equiv.swap none i ∘ c) j = colorClass c (Equiv.swap none i j) := by
    ext x
    simp only [colorClass, mem_filter, mem_univ, true_and, Function.comp_apply]
    exact (Equiv.swap none i).eq_symm_apply.symm
  unfold smallClass
  rw [eq]

lemma mult_spec (G : SimpleGraph (Fin n)) {L : List (Finset (Fin n))} (hl : enumerates G L) :
    3 * (rawCount G L).1 = ∑ c ∈ colorings G, multiplicity c := by
  classical
  have eq (i : Option Bool) :
      (∑ c ∈ colorings G, if smallClass c i then 1 else 0) = (rawCount G L).1 := by
    rw [raw_spec G hl]
    simp only [card_filter]
    rw [swap_sum G i (fun c => if smallClass c i then 1 else 0)]
    simp only [swap_class, Equiv.swap_apply_right]
  simp only [OMA.S_mo_347610_c2.multiplicity, card_filter]
  rw [sum_comm]
  simp [eq]

lemma search_correct (G : SimpleGraph (Fin n)) {L : List (Finset (Fin n))}
    (hl : enumerates G L) : (search G L).1 = true ↔ (colorings G).Nonempty := by
  classical
  rw [(scan_spec G L).1]
  constructor
  · rw [raw_spec G hl]
    intro h
    exact (card_pos.mp h).mono (filter_subset _ _)
  · intro hn
    have hs : 0 < ∑ c ∈ colorings G, multiplicity c := by
      apply sum_pos _ hn
      intro c _
      apply card_pos.mpr
      rcases some_small c with h | h | h
      · exact ⟨none, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · exact ⟨some false, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · exact ⟨some true, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    rw [← mult_spec G hl] at hs
    omega

lemma corrected_spec (G : SimpleGraph (Fin n)) {L : List (Finset (Fin n))}
    (hl : enumerates G L) : correctedCount G L = (colorings G).card := by
  classical
  let w := fun c : Fin n → Option Bool =>
    (1 : ℕ) + (if ¬ smallClass c (some false) then 1 else 0) +
      (if ¬ smallClass c (some false) ∧ ¬ smallClass c (some true) then 1 else 0)
  let p := fun c : Fin n → Option Bool => if smallClass c none then (1 : ℕ) else 0
  let q := fun c : Fin n → Option Bool =>
    if smallClass c none ∧ ¬ smallClass c (some false) then (1 : ℕ) else 0
  let r := fun c : Fin n → Option Bool =>
    if smallClass c none ∧ ¬ smallClass c (some false) ∧ ¬ smallClass c (some true)
    then (1 : ℕ) else 0
  have split_weight (c : Fin n → Option Bool) :
      (if smallClass c none then w c else 0) = p c + q c + r c := by
    by_cases h : smallClass c none <;> simp [p, q, r, w, h]
  unfold correctedCount
  rw [acc_spec _ hl.1, hl.2]
  change (∑ A ∈ candidates G, ∑ b ∈ two (residual G A), w (extendTwo A b)) = _
  rw [extend_sum G w]
  simp only [split_weight, sum_add_distrib]
  rw [swap_sum G (some false) q, swap_sum G (some true) r,
    ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _c ∈ colorings G, (1 : ℕ) := by
      apply sum_congr rfl
      intro c _
      have hs := some_small c
      simp only [p, q, r, swap_class, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : some false ≠ (none : Option Bool))
          (by decide : some false ≠ some true)]
      split_ifs <;> first | rfl | tauto
    _ = _ := by simp

/- 原帖的反例。三角形占满三色，孤立点可任选其中一种。 -/
lemma triangle_spec (c : Fin 4 → Option Bool) :
    c ∈ colorings triangleAndIsolate ↔ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
  rw [proper_spec]
  simp only [triangleAndIsolate, fromRel_adj]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h₁, h₂, h₃⟩ x y e
    fin_cases x <;> fin_cases y <;> simp_all <;> grind

lemma triangle_card : (colorings triangleAndIsolate).card = 18 := by
  let T := (univ : Finset (Option Bool × Option Bool × Option Bool)).filter
    fun u => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2
  have ht : T.card = 6 := by decide
  calc
    _ = (T ×ˢ (univ : Finset (Option Bool))).card := by
      apply card_bij (fun c _ => ((c 0, c 1, c 2), c 3))
      · intro c hc
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (triangle_spec c).mp hc⟩, mem_univ _⟩
      · intro c _ d _ he
        simp only [Prod.mk.injEq] at he
        funext x
        fin_cases x
        · exact he.1.1
        · exact he.1.2.1
        · exact he.1.2.2
        · exact he.2
      · rintro ⟨⟨a, b, d⟩, e⟩ hu
        have h := (mem_filter.mp (mem_product.mp hu).1).2
        exact ⟨![a,b,d,e], (triangle_spec _).mpr h, rfl⟩
    _ = _ := by simp [ht]

lemma triangle_mult (c : Fin 4 → Option Bool) (hc : c ∈ colorings triangleAndIsolate) :
    multiplicity c = 2 := by
  classical
  have cover : ∀ a b d : Option Bool, a ≠ b ∧ a ≠ d ∧ b ≠ d →
      ∀ i : Option Bool, a = i ∨ b = i ∨ d = i := by decide
  have pos (i : Option Bool) : 0 < (colorClass c i).card := by
    apply card_pos.mpr
    rcases cover _ _ _ ((triangle_spec c).mp hc) i with h | h | h
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · exact ⟨2, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have h₁ := pos none
  have h₂ := pos (some true)
  have h₃ := pos (some false)
  have h := classes_total c
  simp only [OMA.S_mo_347610_c2.multiplicity, card_filter, Fintype.sum_option,
    Fintype.sum_bool]
  split_ifs <;> unfold smallClass at * <;> omega

lemma triangle_example {L : List (Finset (Fin 4))} (hl : enumerates triangleAndIsolate L) :
    (rawCount triangleAndIsolate L).1 = 12 ∧
    correctedCount triangleAndIsolate L = 18 ∧
    ∀ c ∈ colorings triangleAndIsolate, multiplicity c = 2 := by
  refine ⟨?_, (corrected_spec _ hl).trans triangle_card, triangle_mult⟩
  have h := mult_spec _ hl
  have he : (∑ c ∈ colorings triangleAndIsolate, multiplicity c) =
      ∑ _c ∈ colorings triangleAndIsolate, (2 : ℕ) := sum_congr rfl triangle_mult
  rw [he, sum_const, triangle_card, smul_eq_mul] at h
  omega

lemma length_spec {G : SimpleGraph (Fin n)} {L : List (Finset (Fin n))}
    (hl : enumerates G L) : L.length = (candidates G).card := by
  rw [← hl.2, List.toFinset_card_of_nodup hl.1]

lemma empty_graph {L : List (Finset (Fin n))} (hl : enumerates ⊥ L) :
    (rawCount ⊥ L).2 = (smallSets n).card := by
  rw [raw_spec _ hl]
  change L.length = _
  rw [length_spec hl]
  have eq : candidates (⊥ : SimpleGraph (Fin n)) = smallSets n := by
    ext A
    simp [cand_spec, small_spec, independent]
  rw [eq]

/- 从小子集删去团内顶点后必然得到一个候选独立集。
   额外记录被删部分（至多十六种），即可恢复输入。 -/
lemma clique_obstruction (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), colorings G = ∅ ∧
      ∀ L, enumerates G L → (search G L).1 = false ∧
        (smallSets n).card ≤ 16 * (search G L).2 := by
  classical
  let e : Fin 4 ↪ Fin n := Fin.castLEEmb hn
  let S := univ.map e
  let G := SimpleGraph.fromRel (fun x y : Fin n => x ∈ S ∧ y ∈ S)
  have hs : S.card = 4 := by simp [S]
  have inside (x : Fin 4) : e x ∈ S := mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hempty : colorings G = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    have hi : Function.Injective (c ∘ e) := by
      intro x y hxy
      by_contra hne
      have edge : G.Adj (e x) (e y) :=
        (fromRel_adj _ _ _).mpr ⟨e.injective.ne hne, Or.inl ⟨inside x, inside y⟩⟩
      exact proper_spec.mp hc _ _ edge hxy
    have h := Fintype.card_le_of_injective _ hi
    simp at h
  refine ⟨G, hempty, ?_⟩
  intro L hl
  have hfalse : (search G L).1 = false := by
    have h := search_correct G hl
    simp [hempty] at h
    exact h
  refine ⟨hfalse, ?_⟩
  rw [(scan_spec G L).2.2 hfalse, length_spec hl]
  have hinj : (smallSets n).card ≤ (S.powerset ×ˢ candidates G).card := by
    apply card_le_card_of_injOn (fun A => (A ∩ S, A \ S))
    · intro A hA
      refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, cand_spec.mpr ⟨?_, ?_⟩⟩
      · exact (card_le_card sdiff_subset).trans ((small_spec A).mp hA)
      · intro x hx y _ hxy
        have hnmem := (mem_sdiff.mp hx).2
        rcases (fromRel_adj _ _ _).mp hxy with ⟨_, h | h⟩
        · exact hnmem h.1
        · exact hnmem h.2
    · intro A _ B _ hab
      have h₁ : A ∩ S = B ∩ S := congrArg Prod.fst hab
      have h₂ : A \ S = B \ S := congrArg Prod.snd hab
      ext x
      by_cases hx : x ∈ S
      · simpa [hx] using (Finset.ext_iff.mp h₁ x)
      · simpa [hx] using (Finset.ext_iff.mp h₂ x)
  simpa [card_product, card_powerset, hs] using hinj

lemma small_card (n : ℕ) :
    (smallSets n).card = ∑ k ∈ range (n / 3 + 1), n.choose k := by
  unfold smallSets
  rw [card_biUnion]
  · simp
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro s hi hj
    exact hne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

def term (n k : ℕ) := 2 ^ (n - k) * n.choose k

lemma total (n : ℕ) : (∑ k ∈ range (n + 1), term n k) = 3 ^ n := by
  simpa [term] using (add_pow (1 : ℕ) 2 n).symm

lemma step (n k : ℕ) (hk : k < n) :
    term n (k+1) * (2 * (k+1)) = term n k * (n-k) := by
  unfold term
  have hp : 2 ^ (n-k) = 2 ^ (n-(k+1)) * 2 := by
    rw [← pow_succ, show n-(k+1)+1 = n-k by omega]
  rw [hp]
  calc
    _ = 2 ^ (n-(k+1)) * 2 * (n.choose (k+1) * (k+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma mode (n k : ℕ) (hk : k ≤ n) : term n k ≤ term n (n / 3) := by
  rcases le_total k (n / 3) with h | h
  · clear hk
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * (k+1) by omega)
      rw [step n k (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * (k+1) by omega)
      rw [step n k (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)

lemma entropy_nat (n : ℕ) :
    2 ^ (n - n/3) * (smallSets n).card ≤ 3 ^ n ∧
    3 ^ n ≤ (n+1) * (2 ^ (n - n/3) * (smallSets n).card) := by
  rw [small_card, ← total n]
  constructor
  · rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (range_mono (show n/3 + 1 ≤ n+1 by omega))
      (f := term n))
    apply sum_le_sum
    intro k hk
    have := mem_range.mp hk
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ ∑ _k ∈ range (n+1), term n (n/3) := by
        apply sum_le_sum
        intro k hk
        exact mode n k (Nat.le_of_lt_succ (mem_range.mp hk))
      _ = (n+1) * term n (n/3) := by simp
      _ ≤ _ := by
        unfold term
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact single_le_sum (f := n.choose) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (Nat.lt_succ_self _))

noncomputable def scale : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)

lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma scale_cube : scale ^ 3 = 4 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

lemma growth_cube : 4 * growth ^ 3 = 27 := by
  change 4 * ((3 : ℝ) / scale) ^ 3 = 27
  rw [div_pow, scale_cube]
  norm_num

lemma growth_gt : (1.883 : ℝ) < growth := by
  by_contra! h
  have hg : 0 ≤ growth := by unfold growth; positivity
  have hc := pow_le_pow_left₀ hg h 3
  linarith [growth_cube]

lemma scale_bounds (n : ℕ) :
    scale ^ n ≤ (2 : ℝ) ^ (n - n/3) ∧ (2 : ℝ) ^ (n - n/3) ≤ 4 * scale ^ n := by
  have hs := scale_pos
  have hc : (scale ^ n) ^ 3 = (2 : ℝ) ^ (2*n) := by
    rw [← pow_mul, mul_comm n, pow_mul, scale_cube, pow_mul]
    norm_num
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hc, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow, hc, show (4 : ℝ) ^ 3 = 2 ^ 6 by norm_num, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma real_bounds (n : ℕ) :
    ((smallSets n).card : ℝ) ≤ growth ^ n ∧
    growth ^ n ≤ 4 * (n + 1 : ℝ) * (smallSets n).card := by
  have hp := pow_pos scale_pos n
  obtain ⟨h₁, h₂⟩ := scale_bounds n
  have hlow : (2 : ℝ) ^ (n - n/3) * (smallSets n).card ≤ 3 ^ n := by
    exact_mod_cast (entropy_nat n).1
  have hhigh : (3 : ℝ) ^ n ≤ (n + 1 : ℝ) * (2 ^ (n - n/3) * (smallSets n).card) := by
    exact_mod_cast (entropy_nat n).2
  change _ ≤ (3 / scale) ^ n ∧ (3 / scale) ^ n ≤ _
  rw [div_pow, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) hlow
  · apply hhigh.trans
    calc
      _ ≤ (n + 1 : ℝ) * ((4 * scale ^ n) * (smallSets n).card) := by gcongr
      _ = _ := by ring

lemma slower (r : ℝ) (hr : 0 ≤ r) (hlt : r < growth) :
    (fun n : ℕ => r ^ n) =o[atTop] (fun n => ((smallSets n).card : ℝ) / 16) := by
  have hg := hr.trans_lt hlt
  have hratio := div_nonneg hr hg.le
  have hlt1 : r / growth < 1 := (div_lt_one hg).mpr hlt
  have ht : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ) * (r / growth) ^ n) atTop
      (nhds 0) := by
    simpa [add_mul] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hratio hlt1).add
        (tendsto_pow_const_mul_const_pow_of_lt_one 0 hratio hlt1)
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < c / 64 by positivity))] with n hn
  change (n + 1 : ℝ) * (r / growth) ^ n < c / 64 at hn
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hg n) (by norm_num)] at hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr n),
    abs_of_nonneg (show 0 ≤ ((smallSets n).card : ℝ) / 16 by positivity)]
  have h := hn.le.trans (mul_le_mul_of_nonneg_left (real_bounds n).2 hc.le)
  apply le_of_mul_le_mul_left _ (show 0 < 64 * (n + 1 : ℝ) by positivity)
  linarith only [h]

end ThreeColourAnalysis

open ThreeColourAnalysis

theorem OMA.solution : type_of% @OMA.S_mo_347610_c2.main := by
  classical
  refine ⟨?_, fun _ hl => triangle_example hl, fun _ _ hl => empty_graph hl,
    fun _ hn => clique_obstruction hn,
    fun n => ⟨small_card n, real_bounds n⟩, growth_cube, by norm_num, by norm_num,
    growth_gt, slower⟩
  intro n G
  refine ⟨fun A => ⟨arc_bound G A, passes_spec _, roots_spec _, countTwo_spec _⟩,
    ⟨nodup_toList _, toList_toFinset _⟩, ?_⟩
  intro L hl
  refine ⟨search_correct G hl, ?_, ?_, ?_, ?_, mult_spec G hl, corrected_spec G hl⟩
  · rw [raw_spec G hl]
    exact (scan_spec G L).2.1
  · rw [raw_spec G hl]
    exact length_spec hl
  · rw [raw_spec G hl]
    exact (length_spec hl).le.trans (card_filter_le _ _)
  · rw [raw_spec G hl]
