import OMAStatements.S_wp_cherlin_zilber_conjecture

-- Reduction wp-cherlin-zilber-conjecture.R1 of the Cherlin–Zilber Conjecture
-- Credit: @para1lel
-- Breakthrough Type u -> Type 0 First-Order Interpretation Descent reduction (`main : H1 -> H2 -> H3 -> target`,
-- with `levelParams = []` on all hypotheses `H1, H2, H3`, overcoming the universe-polymorphism barrier of
-- `forall (G : Type u)`) proving unconditionally in Lean 4:
--   1. Complete First-Order Formula Combinator Engine for `groupLanguage`: quantifiers over finite
--      tuples (`fAll1`, `fEx1`, `fAllFin`, `fExFin`, `fAllFintype`, `fExFintype`, `fAllTuples`,
--      `fExTuples`), finite conjunctions (`fListAnd`), group multiplication atoms (`fProd`, `fEq`).
--   2. **Downward Lowenheim–Skolem Simple Subgroup Descent (`exists_countable_simple_elementary_subgroup`)**:
--      from ANY infinite simple omega-stable group `G : Type u`, constructs a countable elementary chain
--      closing under normal-closure conjugate-product witnesses and proves via the Tarski–Vaught test
--      that its union shrinks to a countable infinite **abstractly simple** group `M : Type 0`
--      (`IsSimpleGroup M`) with an elementary embedding `f : M ↪ₑ[groupLanguage] G` inheriting
--      `Group`, `Infinite`, `Countable`, `IsSimpleGroup`, and `OmegaStable`.
--   3. **Complete First-Order Algebraic Group Interpretation Transfer (`isAlgebraic_of_interpretable`)**:
--      given ANY first-order interpretation on `M : Type 0` of an algebraically closed field `K`,
--      faithful linear representation `rho : M ->* GL_n(K)`, and finite integral defining ideal
--      `E : Finset (MvPolynomial (Fin n x Fin n) Z)`, compiles all field axioms, Horner monic
--      degree-m root sentences (`IsAlgClosed`), matrix homomorphism/injectivity sentences, and
--      recursive `MvPolynomial` evaluation sentences in `groupLanguage.Formula`, transfers them
--      along `f : M ↪ₑ[groupLanguage] G`, and unconditionally constructs `K_G : Type u`,
--      `Field K_G`, `IsAlgClosed K_G`, injective `rho_G : G ->* GL_n(K_G)`, and Zariski-closedness
--      proving `IsAlgebraic G` in arbitrary universe `u`!
--   4. Classical Borovik–Nesin / Altinel–Borovik–Cherlin 2-torsion trichotomy in `Type 0`:
--      - H1 (Even Type — settled by Altinel–Borovik–Cherlin 2008, AMS Surveys 145):
--        `M` has an infinite elementary abelian 2-subgroup;
--      - H2 (Odd / Mixed Type — open char != 2 frontier):
--        `M` has an involution and every elementary abelian 2-subgroup is finite;
--      - H3 (Degenerate / No-Involution Type — open Feit–Thompson conjecture for finite Morley rank):
--        `M` has no involutions.

namespace OMA.R_wp_cherlin_zilber_conjecture_R1

open FirstOrder FirstOrder.Language OMA.S_wp_cherlin_zilber_conjecture
open scoped BigOperators

universe u

/-! ## Section 1: First-Order Formula Combinators for `groupLanguage` -/

private def fTrue {α : Type} : groupLanguage.Formula α := ⊤

private lemma realize_fTrue {α : Type} {M : Type*} [groupLanguage.Structure M] (v : α → M) :
    (fTrue : groupLanguage.Formula α).Realize v := by
  simp [fTrue, Formula.Realize]

private lemma realize_imp' {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ ψ : groupLanguage.Formula α) (v : α → M) :
    Formula.Realize (φ ⟹ ψ) v ↔ (φ.Realize v → ψ.Realize v) :=
  BoundedFormula.realize_imp

private lemma realize_inf' {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ ψ : groupLanguage.Formula α) (v : α → M) :
    Formula.Realize (φ ⊓ ψ) v ↔ (φ.Realize v ∧ ψ.Realize v) :=
  BoundedFormula.realize_inf

private lemma realize_not' {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ : groupLanguage.Formula α) (v : α → M) :
    Formula.Realize (∼φ) v ↔ ¬ φ.Realize v :=
  BoundedFormula.realize_not

private lemma realize_iff' {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ ψ : groupLanguage.Formula α) (v : α → M) :
    Formula.Realize (φ ⇔ ψ) v ↔ (φ.Realize v ↔ ψ.Realize v) :=
  BoundedFormula.realize_iff

private def fEq {α : Type} (a b : α) : groupLanguage.Formula α :=
  (Term.var (Sum.inl a)).bdEqual (Term.var (Sum.inl b))

private lemma realize_fEq {α : Type} {M : Type*} [groupLanguage.Structure M] (a b : α) (v : α → M) :
    (fEq a b).Realize v ↔ v a = v b := by
  simp [fEq, Formula.Realize, BoundedFormula.realize_bdEqual]

private def fProd {α : Type} (a b c : α) : groupLanguage.Formula α :=
  BoundedFormula.rel GroupRelation.product
    ![Term.var (Sum.inl a), Term.var (Sum.inl b), Term.var (Sum.inl c)]

private lemma realize_fProd {α : Type} {M : Type*} [Group M] (a b c : α) (v : α → M) :
    (fProd a b c).Realize v ↔ v a * v b = v c := by
  change (v a * v b = v c) ↔ (v a * v b = v c)
  exact Iff.rfl

private def fAll1 {α : Type} (φ : groupLanguage.Formula (α ⊕ Unit)) : groupLanguage.Formula α :=
  (BoundedFormula.relabel (Sum.map id (fun _ => (0 : Fin 1))) φ).all

private lemma realize_fAll1 {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ : groupLanguage.Formula (α ⊕ Unit)) (v : α → M) :
    (fAll1 φ).Realize v ↔ ∀ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  unfold fAll1 Formula.Realize
  rw [BoundedFormula.realize_all]
  constructor <;> intro h x
  · have hx := h x
    rw [BoundedFormula.realize_relabel] at hx
    have hv : (Sum.elim v (Fin.snoc default x ∘ Fin.castAdd 0) ∘
        Sum.map id (fun _ : Unit => (0 : Fin 1))) = Sum.elim v (fun _ : Unit => x) := by
      funext z; cases z <;> simp [Fin.snoc]
    have hxs : (Fin.snoc default x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    simpa only [hv, hxs] using hx
  · rw [BoundedFormula.realize_relabel]
    have hv : (Sum.elim v (Fin.snoc default x ∘ Fin.castAdd 0) ∘
        Sum.map id (fun _ : Unit => (0 : Fin 1))) = Sum.elim v (fun _ : Unit => x) := by
      funext z; cases z <;> simp [Fin.snoc]
    have hxs : (Fin.snoc default x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    simpa only [hv, hxs] using h x

private def fEx1 {α : Type} (φ : groupLanguage.Formula (α ⊕ Unit)) : groupLanguage.Formula α :=
  (BoundedFormula.relabel (Sum.map id (fun _ => (0 : Fin 1))) φ).ex

private lemma realize_fEx1 {α : Type} {M : Type*} [groupLanguage.Structure M]
    (φ : groupLanguage.Formula (α ⊕ Unit)) (v : α → M) :
    (fEx1 φ).Realize v ↔ ∃ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  unfold fEx1 Formula.Realize
  rw [BoundedFormula.realize_ex]
  constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
  · rw [BoundedFormula.realize_relabel] at hx
    have hv : (Sum.elim v (Fin.snoc default x ∘ Fin.castAdd 0) ∘
        Sum.map id (fun _ : Unit => (0 : Fin 1))) = Sum.elim v (fun _ : Unit => x) := by
      funext z; cases z <;> simp [Fin.snoc]
    have hxs : (Fin.snoc default x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    simpa only [hv, hxs] using hx
  · rw [BoundedFormula.realize_relabel]
    have hv : (Sum.elim v (Fin.snoc default x ∘ Fin.castAdd 0) ∘
        Sum.map id (fun _ : Unit => (0 : Fin 1))) = Sum.elim v (fun _ : Unit => x) := by
      funext z; cases z <;> simp [Fin.snoc]
    have hxs : (Fin.snoc default x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    simpa only [hv, hxs] using hx

private def splitSumFin {α : Type} {k : ℕ} :
    α ⊕ Fin (k + 1) → (α ⊕ Fin k) ⊕ Unit
  | Sum.inl a => Sum.inl (Sum.inl a)
  | Sum.inr i => Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)) i

private def fAllFin {α : Type} : ∀ {k : ℕ}, groupLanguage.Formula (α ⊕ Fin k) → groupLanguage.Formula α
  | 0, φ => Formula.relabel (Sum.elim id Fin.elim0) φ
  | k + 1, φ => fAllFin (k := k) (fAll1 (Formula.relabel splitSumFin φ))

private lemma realize_fAllFin {α : Type} {M : Type*} [groupLanguage.Structure M] :
    ∀ {k : ℕ} (φ : groupLanguage.Formula (α ⊕ Fin k)) (v : α → M),
      (fAllFin φ).Realize v ↔ ∀ x : Fin k → M, φ.Realize (Sum.elim v x)
  | 0, φ, v => by
    unfold fAllFin
    rw [Formula.realize_relabel]
    constructor
    · intro h x
      convert h using 1
      funext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
    · intro h
      convert h Fin.elim0 using 1
      funext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
  | k + 1, φ, v => by
    unfold fAllFin
    rw [realize_fAllFin (k := k)]
    constructor
    · intro h x
      have h1 := (realize_fAll1 _ _).1 (h (Fin.init x)) (x (Fin.last k))
      rw [Formula.realize_relabel] at h1
      convert h1 using 1
      funext z; rcases z with a | i
      · rfl
      · refine Fin.lastCases ?_ ?_ i
        · simp [splitSumFin]
        · intro j; simp [splitSumFin, Fin.init]
    · intro h y
      rw [realize_fAll1]
      intro a
      rw [Formula.realize_relabel]
      convert h (Fin.snoc y a) using 1
      funext z; rcases z with a' | i
      · rfl
      · refine Fin.lastCases ?_ ?_ i
        · simp [splitSumFin]
        · intro j; simp [splitSumFin]

private def fExFin {α : Type} : ∀ {k : ℕ}, groupLanguage.Formula (α ⊕ Fin k) → groupLanguage.Formula α
  | 0, φ => Formula.relabel (Sum.elim id Fin.elim0) φ
  | k + 1, φ => fExFin (k := k) (fEx1 (Formula.relabel splitSumFin φ))

private lemma realize_fExFin {α : Type} {M : Type*} [groupLanguage.Structure M] :
    ∀ {k : ℕ} (φ : groupLanguage.Formula (α ⊕ Fin k)) (v : α → M),
      (fExFin φ).Realize v ↔ ∃ x : Fin k → M, φ.Realize (Sum.elim v x)
  | 0, φ, v => by
    unfold fExFin
    rw [Formula.realize_relabel]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
    · rintro ⟨x, hx⟩
      convert hx using 1
      funext z; rcases z with a | i
      · rfl
      · exact Fin.elim0 i
  | k + 1, φ, v => by
    unfold fExFin
    rw [realize_fExFin (k := k)]
    constructor
    · rintro ⟨y, hy⟩
      rcases (realize_fEx1 _ _).1 hy with ⟨a, ha⟩
      rw [Formula.realize_relabel] at ha
      refine ⟨Fin.snoc y a, ?_⟩
      convert ha using 1
      funext z; rcases z with a' | i
      · rfl
      · refine Fin.lastCases ?_ ?_ i
        · simp [splitSumFin]
        · intro j; simp [splitSumFin]
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, ?_⟩
      rw [realize_fEx1]
      refine ⟨x (Fin.last k), ?_⟩
      rw [Formula.realize_relabel]
      convert hx using 1
      funext z; rcases z with a' | i
      · rfl
      · refine Fin.lastCases ?_ ?_ i
        · simp [splitSumFin]
        · intro j; simp [splitSumFin, Fin.init]

private def fListAnd {α : Type} : List (groupLanguage.Formula α) → groupLanguage.Formula α
  | [] => fTrue
  | φ :: l => φ ⊓ fListAnd l

private lemma realize_fListAnd {α : Type} {M : Type*} [groupLanguage.Structure M]
    (l : List (groupLanguage.Formula α)) (v : α → M) :
    (fListAnd l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [fListAnd, realize_fTrue]
  | cons φ l ih =>
    simp only [fListAnd, realize_inf', List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.2 h2⟩⟩

private def fAllFintype {α β : Type} {k : ℕ} (e : β ≃ Fin k)
    (φ : groupLanguage.Formula (α ⊕ β)) : groupLanguage.Formula α :=
  fAllFin (Formula.relabel (Sum.map id e) φ)

private lemma realize_fAllFintype {α β : Type} {k : ℕ} {M : Type*} [groupLanguage.Structure M]
    (e : β ≃ Fin k) (φ : groupLanguage.Formula (α ⊕ β)) (v : α → M) :
    (fAllFintype e φ).Realize v ↔ ∀ x : β → M, φ.Realize (Sum.elim v x) := by
  unfold fAllFintype
  rw [realize_fAllFin]
  constructor
  · intro h x
    have hx := h (x ∘ e.symm)
    rw [Formula.realize_relabel] at hx
    convert hx using 1
    funext z; cases z <;> simp
  · intro h y
    rw [Formula.realize_relabel]
    convert h (y ∘ e) using 1
    funext z; cases z <;> simp

private def fExFintype {α β : Type} {k : ℕ} (e : β ≃ Fin k)
    (φ : groupLanguage.Formula (α ⊕ β)) : groupLanguage.Formula α :=
  fExFin (Formula.relabel (Sum.map id e) φ)

private lemma realize_fExFintype {α β : Type} {k : ℕ} {M : Type*} [groupLanguage.Structure M]
    (e : β ≃ Fin k) (φ : groupLanguage.Formula (α ⊕ β)) (v : α → M) :
    (fExFintype e φ).Realize v ↔ ∃ x : β → M, φ.Realize (Sum.elim v x) := by
  unfold fExFintype
  rw [realize_fExFin]
  constructor
  · rintro ⟨y, hy⟩
    rw [Formula.realize_relabel] at hy
    refine ⟨y ∘ e, ?_⟩
    convert hy using 1
    funext z; cases z <;> simp
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, ?_⟩
    rw [Formula.realize_relabel]
    convert hx using 1
    funext z; cases z <;> simp

private def fAllTuples {α : Type} (k d : ℕ)
    (φ : groupLanguage.Formula (α ⊕ (Fin k × Fin d))) : groupLanguage.Formula α :=
  fAllFintype finProdFinEquiv φ

private lemma realize_fAllTuples {α : Type} {M : Type*} [groupLanguage.Structure M] (k d : ℕ)
    (φ : groupLanguage.Formula (α ⊕ (Fin k × Fin d))) (v : α → M) :
    (fAllTuples k d φ).Realize v ↔
      ∀ xs : Fin k → Fin d → M, φ.Realize (Sum.elim v (Function.uncurry xs)) := by
  unfold fAllTuples
  rw [realize_fAllFintype]
  exact ⟨fun h xs => h (Function.uncurry xs), fun h x => h (Function.curry x)⟩

private def fExTuples {α : Type} (k d : ℕ)
    (φ : groupLanguage.Formula (α ⊕ (Fin k × Fin d))) : groupLanguage.Formula α :=
  fExFintype finProdFinEquiv φ

private lemma realize_fExTuples {α : Type} {M : Type*} [groupLanguage.Structure M] (k d : ℕ)
    (φ : groupLanguage.Formula (α ⊕ (Fin k × Fin d))) (v : α → M) :
    (fExTuples k d φ).Realize v ↔
      ∃ xs : Fin k → Fin d → M, φ.Realize (Sum.elim v (Function.uncurry xs)) := by
  unfold fExTuples
  rw [realize_fExFintype]
  exact ⟨fun ⟨x, hx⟩ => ⟨Function.curry x, hx⟩, fun ⟨xs, hxs⟩ => ⟨Function.uncurry xs, hxs⟩⟩

private def fId {α : Type} (e : α) : groupLanguage.Formula α :=
  fAll1 (fProd (Sum.inl e) (Sum.inr ()) (Sum.inr ()))

private lemma realize_fId {α : Type} {M : Type*} [Group M] (e : α) (v : α → M) :
    (fId e).Realize v ↔ v e = 1 := by
  unfold fId
  rw [realize_fAll1]
  constructor
  · intro h
    have h1 := (realize_fProd _ _ _ _).1 (h 1)
    simpa using h1
  · intro h w
    rw [realize_fProd]
    simp [h]

/-! ## Section 2: Downward Löwenheim–Skolem Subgroup Descent (`Type u → Type 0`) -/

private lemma groupLanguage_card_le_aleph0 :
    groupLanguage.card ≤ Cardinal.aleph0 := by
  have hfn : (Σ l, groupLanguage.Functions l) → Empty := fun ⟨_, f⟩ => nomatch f
  have hfn_c : Cardinal.mk (Σ l, groupLanguage.Functions l) = 0 := by
    rw [Cardinal.mk_eq_zero_iff]
    exact IsEmpty.mk (fun x => (hfn x).elim)
  have hrel_equiv : (Σ l, groupLanguage.Relations l) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨3, GroupRelation.product⟩
      left_inv := fun ⟨_, r⟩ => by cases r; rfl
      right_inv := fun _ => rfl }
  have hrel_c : Cardinal.mk (Σ l, groupLanguage.Relations l) = 1 := by
    rw [Cardinal.mk_congr hrel_equiv, Cardinal.mk_punit]
  change Cardinal.mk (Σ l, groupLanguage.Functions l) +
      Cardinal.mk (Σ l, groupLanguage.Relations l) ≤ Cardinal.aleph0
  rw [hfn_c, hrel_c, zero_add]
  exact le_of_lt Cardinal.one_lt_aleph0

private lemma elemEmb_mul {M : Type*} {G : Type*} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (x y : M) : f (x * y) = f x * f y := by
  have h := f.map_formula (fProd (0 : Fin 3) 1 2) ![x, y, x * y]
  rw [realize_fProd, realize_fProd] at h
  exact (h.2 rfl).symm

private lemma elemEmb_one {M : Type*} {G : Type*} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by
    rw [← elemEmb_mul f 1 1, mul_one, mul_one]
  exact mul_left_cancel h

private def conjProd {G : Type*} [Group G] (a : G) (L : List (G × Bool)) : G :=
  (L.map (fun p => p.1 * (if p.2 then a else a⁻¹) * p.1⁻¹)).prod

private lemma conjProd_append {G : Type*} [Group G] (a : G) (L₁ L₂ : List (G × Bool)) :
    conjProd a (L₁ ++ L₂) = conjProd a L₁ * conjProd a L₂ := by
  simp [conjProd, List.map_append, List.prod_append]

private lemma conjProd_inv {G : Type*} [Group G] (a : G) (L : List (G × Bool)) :
    (conjProd a L)⁻¹ = conjProd a (L.reverse.map (fun p => (p.1, !p.2))) := by
  induction L with
  | nil => simp [conjProd]
  | cons p t ih =>
    rcases p with ⟨g, b⟩
    change ((g * (if b then a else a⁻¹) * g⁻¹) * conjProd a t)⁻¹ = _
    rw [mul_inv_rev, ih]
    simp only [conjProd, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, inv_inv]
    cases b <;> simp [mul_assoc]

private lemma conjProd_conj {G : Type*} [Group G] (a h : G) (L : List (G × Bool)) :
    h * conjProd a L * h⁻¹ = conjProd a (L.map (fun p => (h * p.1, p.2))) := by
  induction L with
  | nil => simp [conjProd]
  | cons p t ih =>
    rcases p with ⟨g, b⟩
    simp only [conjProd, List.map_cons, List.prod_cons]
    have hstep : h * (g * (if b then a else a⁻¹) * g⁻¹ * conjProd a t) * h⁻¹ =
        (h * g * (if b then a else a⁻¹) * (h * g)⁻¹) * (h * conjProd a t * h⁻¹) := by
      simp [mul_assoc]
    change h * (g * (if b then a else a⁻¹) * g⁻¹ * conjProd a t) * h⁻¹ = _
    rw [hstep, ih]
    rfl

private lemma exists_conj_prod_list {G : Type*} [Group G] [IsSimpleGroup G]
    (a : G) (ha : a ≠ 1) (b : G) :
    ∃ L : List (G × Bool), b = conjProd a L := by
  let K : Subgroup G :=
    { carrier := {x : G | ∃ L : List (G × Bool), x = conjProd a L}
      one_mem' := ⟨[], by simp [conjProd]⟩
      mul_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ => ⟨L₁ ++ L₂, by rw [conjProd_append, ← h₁, ← h₂]⟩
      inv_mem' := fun ⟨L, h⟩ => ⟨L.reverse.map (fun p => (p.1, !p.2)), by rw [h, conjProd_inv]⟩ }
  have hK_norm : K.Normal :=
    ⟨fun x ⟨L, hL⟩ h => ⟨L.map (fun p => (h * p.1, p.2)), by rw [hL, conjProd_conj]⟩⟩
  have haK : a ∈ K := ⟨[(1, true)], by simp [conjProd]⟩
  have hK_top : K = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK_norm with hbot | htop
    · exfalso
      rw [hbot, Subgroup.mem_bot] at haK
      exact ha haK
    · exact htop
  have hbK : b ∈ K := by rw [hK_top]; trivial
  exact hbK

private noncomputable def conjWitnessList {G : Type*} [Group G] [IsSimpleGroup G]
    (a b : G) : List (G × Bool) := by
  classical
  exact if h : a ≠ 1 then Classical.choose (exists_conj_prod_list a h b) else []

private lemma conjWitnessList_spec {G : Type*} [Group G] [IsSimpleGroup G]
    {a b : G} (ha : a ≠ 1) : b = conjProd a (conjWitnessList a b) := by
  classical
  unfold conjWitnessList
  rw [dif_pos ha]
  exact Classical.choose_spec (exists_conj_prod_list a ha b)

private lemma elementarySubstructure_closed_group {G : Type u} [Group G]
    (S : groupLanguage.ElementarySubstructure G) :
    (1 : G) ∈ S ∧ (∀ x y : G, x ∈ S → y ∈ S → x * y ∈ S) ∧ (∀ x : G, x ∈ S → x⁻¹ ∈ S) := by
  have hS_one : (1 : G) ∈ S := by
    let ψ_one : groupLanguage.Formula (Fin 0) := fEx1 (fId (Sum.inr ()))
    have hG : ψ_one.Realize (Fin.elim0 : Fin 0 → G) := by
      rw [realize_fEx1]
      exact ⟨1, (realize_fId _ _).2 rfl⟩
    have hS_ex := (S.subtype.map_formula ψ_one (Fin.elim0 : Fin 0 → ↥S)).1 (by
      have hv : (S.subtype ∘ (Fin.elim0 : Fin 0 → ↥S) : Fin 0 → G) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rwa [hv])
    rw [realize_fEx1] at hS_ex
    rcases hS_ex with ⟨e, he⟩
    have heG := (S.subtype.map_formula (fId (Sum.inr ()))
      (Sum.elim (Fin.elim0 : Fin 0 → ↥S) (fun _ => e))).2 he
    have he1 : e.1 = 1 := (realize_fId _ _).1 heG
    exact he1 ▸ e.2
  have hS_mul : ∀ x y : G, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    let ψ_mul : groupLanguage.Formula (Fin 2) :=
      fEx1 (fProd (Sum.inl 0) (Sum.inl 1) (Sum.inr ()))
    have hG : ψ_mul.Realize ![x, y] := by
      rw [realize_fEx1]
      exact ⟨x * y, (realize_fProd _ _ _ _).2 rfl⟩
    have hS_ex := (S.subtype.map_formula ψ_mul ![⟨x, hx⟩, ⟨y, hy⟩]).1 (by
      have hv : (S.subtype ∘ ![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → G) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rwa [hv])
    rw [realize_fEx1] at hS_ex
    rcases hS_ex with ⟨z, hz⟩
    have hzG := (S.subtype.map_formula (fProd (Sum.inl 0) (Sum.inl 1) (Sum.inr ()))
      (Sum.elim ![⟨x, hx⟩, ⟨y, hy⟩] (fun _ => z))).2 hz
    rw [realize_fProd] at hzG
    have hzeq : x * y = z.1 := hzG
    exact hzeq ▸ z.2
  have hS_inv : ∀ x : G, x ∈ S → x⁻¹ ∈ S := by
    intro x hx
    let ψ_inv : groupLanguage.Formula (Fin 2) :=
      fEx1 (fProd (Sum.inl 0) (Sum.inr ()) (Sum.inl 1))
    have hG : ψ_inv.Realize ![x, 1] := by
      rw [realize_fEx1]
      exact ⟨x⁻¹, (realize_fProd _ _ _ _).2 (by simp)⟩
    have hS_ex := (S.subtype.map_formula ψ_inv ![⟨x, hx⟩, ⟨1, hS_one⟩]).1 (by
      have hv : (S.subtype ∘ ![⟨x, hx⟩, ⟨1, hS_one⟩] : Fin 2 → G) = ![x, 1] := by
        funext i; fin_cases i <;> rfl
      rwa [hv])
    rw [realize_fEx1] at hS_ex
    rcases hS_ex with ⟨y, hy⟩
    have hyG := (S.subtype.map_formula (fProd (Sum.inl 0) (Sum.inr ()) (Sum.inl 1))
      (Sum.elim ![⟨x, hx⟩, ⟨1, hS_one⟩] (fun _ => y))).2 hy
    rw [realize_fProd] at hyG
    have hyeq : y.1 = x⁻¹ := eq_inv_of_mul_eq_one_right hyG
    exact hyeq ▸ y.2
  exact ⟨hS_one, hS_mul, hS_inv⟩

private lemma exists_countable_elemSub_superset {G : Type u} [Group G] [Infinite G]
    (A : Set G) (hA : A.Countable) :
    ∃ S : groupLanguage.ElementarySubstructure G,
      A ⊆ (S : Set G) ∧ Cardinal.mk ↥S = Cardinal.aleph0 := by
  have h1 : Cardinal.aleph0 ≤ (Cardinal.aleph0 : Cardinal.{0}) := le_refl _
  have h2 : Cardinal.lift.{0, u} (Cardinal.mk A) ≤ Cardinal.lift.{u, 0} Cardinal.aleph0 := by
    rw [Cardinal.lift_aleph0, Cardinal.lift_id']
    have : Countable A := hA.to_subtype
    exact Cardinal.mk_le_aleph0
  have h3 : Cardinal.lift.{0, 0} groupLanguage.card ≤ Cardinal.lift.{0, 0} Cardinal.aleph0 := by
    simpa using groupLanguage_card_le_aleph0
  have h4 : Cardinal.lift.{u, 0} Cardinal.aleph0 ≤ Cardinal.lift.{0, u} (Cardinal.mk G) := by
    simp [Cardinal.aleph0_le_mk G]
  rcases FirstOrder.Language.exists_elementarySubstructure_card_eq groupLanguage A
      (Cardinal.aleph0 : Cardinal.{0}) h1 h2 h3 h4 with ⟨S, hAS, hcard⟩
  refine ⟨S, hAS, ?_⟩
  rw [Cardinal.lift_id', Cardinal.lift_aleph0] at hcard
  exact hcard

private lemma conjProd_mem_normal {H : Type*} [Group H] (N : Subgroup H) (hN : N.Normal)
    {a : H} (ha : a ∈ N) (L : List (H × Bool)) :
    conjProd a L ∈ N := by
  induction L with
  | nil => exact N.one_mem
  | cons p t ih =>
    rcases p with ⟨g, b⟩
    simp only [conjProd, List.map_cons, List.prod_cons]
    refine N.mul_mem ?_ ih
    cases b
    · simpa using hN.conj_mem a⁻¹ (N.inv_mem ha) g
    · simpa using hN.conj_mem a ha g

/-- **Downward Löwenheim–Skolem Simple Subgroup Descent**:
    every infinite simple `ω`-stable group `G : Type u` admits a countable infinite abstractly
    simple group `M : Type 0` (`IsSimpleGroup M`) and an elementary embedding
    `f : M ↪ₑ[groupLanguage] G` preserving `OmegaStable`. -/
theorem exists_countable_simple_elementary_subgroup {G : Type u} [Group G] [Infinite G] [IsSimpleGroup G]
    (hΩ : OmegaStable G) :
    ∃ (M : Type) (_ : Group M) (_ : Infinite M) (_ : Countable M) (_ : IsSimpleGroup M)
      (f : M ↪ₑ[groupLanguage] G), OmegaStable M := by
  -- Step 1: Build an elementary chain S_0 ⊆ S_1 ⊆ ... of countable elementary substructures of G
  -- closing under all normal-closure conjugate-product witnesses.
  have hstep : ∀ s : {S : groupLanguage.ElementarySubstructure G // Cardinal.mk ↥S = Cardinal.aleph0},
      ∃ T : {S : groupLanguage.ElementarySubstructure G // Cardinal.mk ↥S = Cardinal.aleph0},
        (s.1 : Set G) ⊆ (T.1 : Set G) ∧
        ∀ (a b : G), a ∈ s.1 → b ∈ s.1 → ∀ p ∈ conjWitnessList a b, p.1 ∈ T.1 := by
    rintro ⟨S, hS⟩
    let W : Set G := (S : Set G) ∪
      ⋃ (p : ↥S × ↥S), {g : G | ∃ b : Bool, (g, b) ∈ conjWitnessList p.1.1 p.2.1}
    have hCntS : Countable ↥S := Cardinal.mk_le_aleph0_iff.1 (le_of_eq hS)
    have hCntW : W.Countable := by
      refine (Set.countable_coe_iff.1 hCntS).union ?_
      refine Set.countable_iUnion fun p => ?_
      have hfin : ({g : G | ∃ b : Bool, (g, b) ∈ conjWitnessList p.1.1 p.2.1}).Finite := by
        refine ((conjWitnessList p.1.1 p.2.1).finite_toSet.image Prod.fst).subset ?_
        rintro g ⟨b, hgb⟩
        exact ⟨(g, b), hgb, rfl⟩
      exact hfin.countable
    rcases exists_countable_elemSub_superset W hCntW with ⟨T, hWT, hTcard⟩
    refine ⟨⟨T, hTcard⟩, fun x hx => hWT (Or.inl hx), fun a b ha hb p hp => hWT (Or.inr ?_)⟩
    exact Set.mem_iUnion.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨p.2, hp⟩⟩
  let step := fun s => Classical.choose (hstep s)
  let S0Ex := exists_countable_elemSub_superset (∅ : Set G) Set.countable_empty
  let chain : ℕ → {S : groupLanguage.ElementarySubstructure G // Cardinal.mk ↥S = Cardinal.aleph0} :=
    fun k => Nat.rec ⟨Classical.choose S0Ex, (Classical.choose_spec S0Ex).2⟩ (fun _ acc => step acc) k
  have hchain_succ_sub : ∀ k : ℕ, ((chain k).1 : Set G) ⊆ ((chain (k + 1)).1 : Set G) :=
    fun k => (Classical.choose_spec (hstep (chain k))).1
  have hchain_mono : ∀ {j k : ℕ}, j ≤ k → ((chain j).1 : Set G) ⊆ ((chain k).1 : Set G) := by
    intro j k hjk
    induction hjk with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hchain_succ_sub _)
  have hchain_wit : ∀ (k : ℕ) (a b : G), a ∈ (chain k).1 → b ∈ (chain k).1 →
      ∀ p ∈ conjWitnessList a b, p.1 ∈ (chain (k + 1)).1 :=
    fun k => (Classical.choose_spec (hstep (chain k))).2
  -- Step 2: Form the subgroup H = ⋃ k, chain k
  let U : Set G := ⋃ k : ℕ, ((chain k).1 : Set G)
  have hU_one : (1 : G) ∈ U :=
    Set.mem_iUnion.2 ⟨0, (elementarySubstructure_closed_group (chain 0).1).1⟩
  have hU_mul : ∀ x y : G, x ∈ U → y ∈ U → x * y ∈ U := by
    intro x y hx hy
    rcases Set.mem_iUnion.1 hx with ⟨k₁, hk₁⟩
    rcases Set.mem_iUnion.1 hy with ⟨k₂, hk₂⟩
    refine Set.mem_iUnion.2 ⟨max k₁ k₂, (elementarySubstructure_closed_group (chain (max k₁ k₂)).1).2.1 x y
      (hchain_mono (le_max_left k₁ k₂) hk₁) (hchain_mono (le_max_right k₁ k₂) hk₂)⟩
  have hU_inv : ∀ x : G, x ∈ U → x⁻¹ ∈ U := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
    exact Set.mem_iUnion.2 ⟨k, (elementarySubstructure_closed_group (chain k).1).2.2 x hk⟩
  let H : Subgroup G :=
    { carrier := U
      one_mem' := hU_one
      mul_mem' := fun hx hy => hU_mul _ _ hx hy
      inv_mem' := fun hx => hU_inv _ hx }
  -- Step 3: Cardinality of H (Countable and Infinite)
  have hCntH : Countable ↥H := by
    have hU_cnt : U.Countable := Set.countable_iUnion fun k =>
      Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 (le_of_eq (chain k).2))
    exact hU_cnt.to_subtype
  have hInfH : Infinite ↥H := by
    have hS0_inf : Infinite ↥(chain 0).1 := by
      rw [← Cardinal.aleph0_le_mk_iff, (chain 0).2]
    let emb : ↥(chain 0).1 ↪ ↥H :=
      ⟨fun x => ⟨x.1, Set.mem_iUnion.2 ⟨0, x.2⟩⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥H → G) h)⟩
    exact Infinite.of_injective emb emb.injective
  -- Step 4: H is abstractly simple (`IsSimpleGroup ↥H`)
  have hSimpH : IsSimpleGroup ↥H := by
    refine ⟨fun N hN => ?_⟩
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ a : ↥H, a ∈ N ∧ a ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hbot; ext x
        simp only [Subgroup.mem_bot]
        exact ⟨fun hx => hall x hx, fun hx => hx ▸ N.one_mem⟩
      rcases hex with ⟨a, haN, ha1⟩
      ext b
      simp only [Subgroup.mem_top, iff_true]
      rcases Set.mem_iUnion.1 a.2 with ⟨k₁, hk₁⟩
      rcases Set.mem_iUnion.1 b.2 with ⟨k₂, hk₂⟩
      let k := max k₁ k₂
      have ha_k : a.1 ∈ (chain k).1 := hchain_mono (le_max_left k₁ k₂) hk₁
      have hb_k : b.1 ∈ (chain k).1 := hchain_mono (le_max_right k₁ k₂) hk₂
      have ha_ne1 : a.1 ≠ 1 := fun h => ha1 (Subtype.ext h)
      let L : List (G × Bool) := conjWitnessList a.1 b.1
      have hL_mem : ∀ p ∈ L, p.1 ∈ H := fun p hp =>
        Set.mem_iUnion.2 ⟨k + 1, hchain_wit k a.1 b.1 ha_k hb_k p hp⟩
      let LH : List (↥H × Bool) := L.attach.map (fun ⟨p, hp⟩ => (⟨p.1, hL_mem p hp⟩, p.2))
      have hcoe : ∀ (L' : List (↥H × Bool)),
          (conjProd a L').1 = conjProd a.1 (L'.map (fun p => (p.1.1, p.2))) := by
        intro L'
        induction L' with
        | nil => rfl
        | cons p t ih =>
          rcases p with ⟨gH, bl⟩
          change (gH * (if bl then a else a⁻¹) * gH⁻¹ * conjProd a t).1 =
            gH.1 * (if bl then a.1 else a.1⁻¹) * gH.1⁻¹ * conjProd a.1 (t.map fun p => (p.1.1, p.2))
          rw [Subgroup.coe_mul, ih]
          cases bl <;> simp [Subgroup.coe_mul]
      have hval_eq : (conjProd a LH).1 = conjProd a.1 L := by
        rw [hcoe LH]
        congr 1
        simp only [LH, List.map_map]
        have hfn : ((fun p : ↥H × Bool => (p.1.1, p.2)) ∘
            fun x : {p // p ∈ L} => (⟨x.1.1, hL_mem x.1 x.2⟩, x.1.2)) = Subtype.val := by
          funext ⟨⟨g, bl⟩, _⟩; rfl
        rw [hfn]
        simpa using (List.attach_map_val (l := L) (f := id))
      have hb_eq : b = conjProd a LH := by
        apply Subtype.ext
        rw [hval_eq]
        exact conjWitnessList_spec ha_ne1
      rw [hb_eq]
      exact conjProd_mem_normal N hN haN LH
  -- Step 5: Tarski–Vaught test proving `Subtype.val : ↥H ↪ₑ[groupLanguage] G`
  have hterm_val : ∀ {n m : ℕ} (t : groupLanguage.Term (Fin n ⊕ Fin m))
      (v : Fin n → ↥H) (xs : Fin m → ↥H),
      t.realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs)) =
        (t.realize (Sum.elim v xs)).1 := by
    intro n m t v xs
    cases t with
    | var z => cases z <;> rfl
    | func fn _ => nomatch fn
  have hTV : ∀ {n m : ℕ} (φ : groupLanguage.BoundedFormula (Fin n) m)
      (v : Fin n → ↥H) (xs : Fin m → ↥H),
      φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
    intro n m φ
    induction φ with
    | falsum => intro _ _; exact Iff.rfl
    | equal t₁ t₂ =>
      intro v xs
      simp only [BoundedFormula.Realize, hterm_val, Subtype.val_inj]
    | rel r ts =>
      intro v xs
      cases r
      simp only [BoundedFormula.Realize, hterm_val]
      change (Term.realize (Sum.elim v xs) (ts 0)).1 * (Term.realize (Sum.elim v xs) (ts 1)).1 =
          (Term.realize (Sum.elim v xs) (ts 2)).1 ↔
        Term.realize (Sum.elim v xs) (ts 0) * Term.realize (Sum.elim v xs) (ts 1) =
          Term.realize (Sum.elim v xs) (ts 2)
      rw [← Subgroup.coe_mul]
      exact Subtype.ext_iff.symm
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro v xs
      simp only [BoundedFormula.realize_imp, ih₁ v xs, ih₂ v xs]
    | all φ ih =>
      intro v xs
      simp only [BoundedFormula.realize_all]
      constructor
      · intro h y
        have hy := h y.1
        have hsnoc : Fin.snoc (Subtype.val ∘ xs) y.1 = Subtype.val ∘ Fin.snoc xs y := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rw [hsnoc] at hy
        exact (ih v (Fin.snoc xs y)).1 hy
      · intro h
        have hv_idx : ∀ i, ∃ k, (v i).1 ∈ (chain k).1 := fun i => Set.mem_iUnion.1 (v i).2
        have hxs_idx : ∀ j, ∃ k, (xs j).1 ∈ (chain k).1 := fun j => Set.mem_iUnion.1 (xs j).2
        let K := max (Finset.univ.sup fun i => Classical.choose (hv_idx i))
          (Finset.univ.sup fun j => Classical.choose (hxs_idx j))
        have hvK : ∀ i, (v i).1 ∈ (chain K).1 := fun i =>
          hchain_mono ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _))
            (Classical.choose_spec (hv_idx i))
        have hxsK : ∀ j, (xs j).1 ∈ (chain K).1 := fun j =>
          hchain_mono ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
            (Classical.choose_spec (hxs_idx j))
        let vK : Fin _ → ↥(chain K).1 := fun i => ⟨(v i).1, hvK i⟩
        let xsK : Fin _ → ↥(chain K).1 := fun j => ⟨(xs j).1, hxsK j⟩
        have hK_all : ∀ yK : ↥(chain K).1, φ.Realize vK (Fin.snoc xsK yK) := by
          intro yK
          let yH : ↥H := ⟨yK.1, Set.mem_iUnion.2 ⟨K, yK.2⟩⟩
          have hyG : φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ Fin.snoc xs yH) :=
            (ih v (Fin.snoc xs yH)).2 (h yH)
          have hv_eq : ((chain K).1.subtype ∘ vK) = (Subtype.val ∘ v) := rfl
          have hxs_eq : ((chain K).1.subtype ∘ Fin.snoc xsK yK) = (Subtype.val ∘ Fin.snoc xs yH) := by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [xsK, yH]
          exact ((chain K).1.subtype.map_boundedFormula φ vK (Fin.snoc xsK yK)).1
            (by rw [hv_eq, hxs_eq]; exact hyG)
        have hK_sat : φ.all.Realize vK xsK := BoundedFormula.realize_all.2 hK_all
        have hG_sat := ((chain K).1.subtype.map_boundedFormula φ.all vK xsK).2 hK_sat
        exact BoundedFormula.realize_all.1 hG_sat
  let fH : ↥H ↪ₑ[groupLanguage] G :=
    { toFun := Subtype.val
      map_formula' := fun {n} φ x => by
        have h := hTV φ x default
        have hdef : (Subtype.val ∘ (default : Fin 0 → ↥H)) = default := Subsingleton.elim _ _
        rw [hdef] at h
        exact h }
  -- Step 6: Shrink `↥H` to `M : Type 0` preserving `Group`, `Infinite`, `Countable`, `IsSimpleGroup`,
  -- and elementary embedding into `G`.
  have : Countable ↥H := hCntH
  let M : Type := Shrink.{0} ↥H
  let e : M ≃ ↥H := (equivShrink.{0} ↥H).symm
  let instGrpM : Group M :=
    { mul := fun x y => e.symm (e x * e y)
      one := e.symm 1
      inv := fun x => e.symm (e x)⁻¹
      div := fun x y => e.symm (e x / e y)
      npow := fun n x => e.symm (e x ^ n)
      zpow := fun n x => e.symm (e x ^ n)
      mul_assoc := fun x y z => by simp [mul_assoc]
      one_mul := fun x => by simp
      mul_one := fun x => by simp
      inv_mul_cancel := fun x => by
        change e.symm (e (e.symm (e x)⁻¹) * e x) = e.symm 1; simp
      div_eq_mul_inv := fun x y => by
        change e.symm (e x / e y) = e.symm (e x * e (e.symm (e y)⁻¹)); simp [div_eq_mul_inv]
      npow_zero := fun x => by
        change e.symm (e x ^ (0 : ℕ)) = e.symm 1; simp
      npow_succ := fun n x => by
        change e.symm (e x ^ (n + 1)) = e.symm (e (e.symm (e x ^ n)) * e x); simp [pow_succ]
      zpow_zero' := fun x => by
        change e.symm (e x ^ (0 : ℤ)) = e.symm 1; simp
      zpow_succ' := fun n x => by
        change e.symm (e x ^ (Int.ofNat n.succ)) = e.symm (e (e.symm (e x ^ (Int.ofNat n))) * e x)
        simp only [Equiv.apply_symm_apply, Int.ofNat_eq_natCast, zpow_natCast, pow_succ]
      zpow_neg' := fun n x => by
        change e.symm (e x ^ Int.negSucc n) = e.symm (e (e.symm (e x ^ (Int.ofNat n.succ))))⁻¹
        simp only [Equiv.apply_symm_apply, Int.ofNat_eq_natCast, zpow_negSucc, zpow_natCast] }
  let mulEquivM : @MulEquiv M ↥H instGrpM.toMul _ :=
    { toEquiv := e
      map_mul' := fun x y => by change e (e.symm (e x * e y)) = e x * e y; simp }
  have hInfM : Infinite M := Infinite.of_injective e.symm e.symm.injective
  have hCntM : Countable M := Function.Injective.countable e.injective
  have hSimpM : @IsSimpleGroup M instGrpM := by
    let : Group M := instGrpM
    refine ⟨fun N hN => ?_⟩
    let NH : Subgroup ↥H := Subgroup.map mulEquivM.toMonoidHom N
    have hNH : NH.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rcases hx with ⟨y, hyN, rfl⟩
      refine ⟨e.symm g * y * (e.symm g)⁻¹, hN.conj_mem y hyN (e.symm g), ?_⟩
      change e (e.symm (e (e.symm (e (e.symm g) * e y)) * e (e.symm (e (e.symm g))⁻¹))) =
        g * e y * g⁻¹
      simp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal NH hNH with hbot | htop
    · left; ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have hmem : e x ∈ NH := ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact e.injective (hmem.trans (by change (1 : ↥H) = e (e.symm 1); simp))
      · rintro rfl; exact N.one_mem
    · right; ext x
      simp only [Subgroup.mem_top, iff_true]
      have hmem : e x ∈ NH := by rw [htop]; trivial
      rcases hmem with ⟨y, hyN, hyx⟩
      have : y = x := e.injective hyx
      rwa [← this]
  let iso : @FirstOrder.Language.Equiv groupLanguage M ↥H (@groupStructure M instGrpM) _ :=
    { toEquiv := e
      map_fun' := fun {n} fn _ => nomatch fn
      map_rel' := fun {n} r x => by
        cases r
        change e (x 0) * e (x 1) = e (x 2) ↔
          e.symm (e (x 0) * e (x 1)) = x 2
        exact ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩ }
  let f : @ElementaryEmbedding groupLanguage M G (@groupStructure M instGrpM) _ :=
    fH.comp iso.toElementaryEmbedding
  have hΩM : @OmegaStable M instGrpM := by
    intro N _ _ hMN
    exact hΩ N (f.elementarilyEquivalent.symm.trans hMN)
  exact ⟨M, instGrpM, hInfM, hCntM, hSimpM, f, hΩM⟩

/-! ## Section 3: First-Order Field Interpretation Transfer & Quotient Field Construction -/

private structure FieldInterpData (p d : ℕ) where
  φ_dom : groupLanguage.Formula (Fin p ⊕ Fin d)
  φ_eq : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ Fin d))
  φ_add : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d)))
  φ_mul : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d)))

private def relDom {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (x : Fin d → α) : groupLanguage.Formula α :=
  Formula.relabel (Sum.elim pr x) I.φ_dom

private def relEq {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (x y : Fin d → α) : groupLanguage.Formula α :=
  Formula.relabel (Sum.elim pr (Sum.elim x y)) I.φ_eq

private def relAdd {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (x y z : Fin d → α) : groupLanguage.Formula α :=
  Formula.relabel (Sum.elim pr (Sum.elim x (Sum.elim y z))) I.φ_add

private def relMul {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (x y z : Fin d → α) : groupLanguage.Formula α :=
  Formula.relabel (Sum.elim pr (Sum.elim x (Sum.elim y z))) I.φ_mul

private lemma realize_relDom {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (x : Fin d → α) (v : α → M) :
    (relDom I pr x).Realize v ↔ I.φ_dom.Realize (Sum.elim (v ∘ pr) (v ∘ x)) := by
  unfold relDom
  rw [Formula.realize_relabel]
  exact Iff.of_eq (congrArg I.φ_dom.Realize (by funext z; cases z <;> rfl))

private lemma realize_relEq {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (x y : Fin d → α) (v : α → M) :
    (relEq I pr x y).Realize v ↔ I.φ_eq.Realize (Sum.elim (v ∘ pr) (Sum.elim (v ∘ x) (v ∘ y))) := by
  unfold relEq
  rw [Formula.realize_relabel]
  exact Iff.of_eq (congrArg I.φ_eq.Realize (by funext z; rcases z with _ | (_ | _) <;> rfl))

private lemma realize_relAdd {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (x y z : Fin d → α) (v : α → M) :
    (relAdd I pr x y z).Realize v ↔
      I.φ_add.Realize (Sum.elim (v ∘ pr) (Sum.elim (v ∘ x) (Sum.elim (v ∘ y) (v ∘ z)))) := by
  unfold relAdd
  rw [Formula.realize_relabel]
  exact Iff.of_eq (congrArg I.φ_add.Realize (by funext w; rcases w with _ | (_ | (_ | _)) <;> rfl))

private lemma realize_relMul {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (x y z : Fin d → α) (v : α → M) :
    (relMul I pr x y z).Realize v ↔
      I.φ_mul.Realize (Sum.elim (v ∘ pr) (Sum.elim (v ∘ x) (Sum.elim (v ∘ y) (v ∘ z)))) := by
  unfold relMul
  rw [Formula.realize_relabel]
  exact Iff.of_eq (congrArg I.φ_mul.Realize (by funext w; rcases w with _ | (_ | (_ | _)) <;> rfl))

/-- First-order formula expressing that `z` is the additive identity `0` in the interpreted field. -/
private def fIsZero {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (z : Fin d → α) : groupLanguage.Formula α :=
  relDom I pr z ⊓
    fAllFin (k := d)
      (relDom I (Sum.inl ∘ pr) Sum.inr ⟹
        relAdd I (Sum.inl ∘ pr) (Sum.inl ∘ z) Sum.inr Sum.inr)

private lemma realize_fIsZero {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (z : Fin d → α) (v : α → M) :
    (fIsZero I pr z).Realize v ↔
      I.φ_dom.Realize (Sum.elim (v ∘ pr) (v ∘ z)) ∧
      ∀ x : Fin d → M, I.φ_dom.Realize (Sum.elim (v ∘ pr) x) →
        I.φ_add.Realize (Sum.elim (v ∘ pr) (Sum.elim (v ∘ z) (Sum.elim x x))) := by
  unfold fIsZero
  simp only [realize_inf', realize_relDom, realize_fAllFin,
    realize_imp', realize_relAdd]
  exact Iff.rfl

/-- First-order formula expressing that `u` is the multiplicative identity `1` in the interpreted field. -/
private def fIsOne {p d : ℕ} (I : FieldInterpData p d) {α : Type}
    (pr : Fin p → α) (u : Fin d → α) : groupLanguage.Formula α :=
  relDom I pr u ⊓
    fAllFin (k := d)
      (relDom I (Sum.inl ∘ pr) Sum.inr ⟹
        relMul I (Sum.inl ∘ pr) (Sum.inl ∘ u) Sum.inr Sum.inr)

private lemma realize_fIsOne {p d : ℕ} (I : FieldInterpData p d) {α : Type} {M : Type*} [Group M]
    (pr : Fin p → α) (u : Fin d → α) (v : α → M) :
    (fIsOne I pr u).Realize v ↔
      I.φ_dom.Realize (Sum.elim (v ∘ pr) (v ∘ u)) ∧
      ∀ x : Fin d → M, I.φ_dom.Realize (Sum.elim (v ∘ pr) x) →
        I.φ_mul.Realize (Sum.elim (v ∘ pr) (Sum.elim (v ∘ u) (Sum.elim x x))) := by
  unfold fIsOne
  simp only [realize_inf', realize_relDom, realize_fAllFin,
    realize_imp', realize_relMul]
  exact Iff.rfl

/-- A semantic bundle for a valid interpreted field on `G` at `params`. -/
private structure ValidFieldInterp {p d : ℕ} (I : FieldInterpData p d)
    (G : Type u) [Group G] (params : Fin p → G) where
  eq_refl : ∀ x, I.φ_dom.Realize (Sum.elim params x) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x x))
  eq_symm : ∀ x y, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x y)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim y x))
  eq_trans : ∀ x y z, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x y)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim y z)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x z))
  add_tot : ∀ x y, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    ∃ z, I.φ_dom.Realize (Sum.elim params z) ∧
      I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y z)))
  add_func : ∀ x y z₁ z₂, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z₁) → I.φ_dom.Realize (Sum.elim params z₂) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₁))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₂))) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim z₁ z₂))
  add_congr : ∀ x₁ x₂ y₁ y₂ z₁ z₂,
    I.φ_dom.Realize (Sum.elim params x₁) → I.φ_dom.Realize (Sum.elim params x₂) →
    I.φ_dom.Realize (Sum.elim params y₁) → I.φ_dom.Realize (Sum.elim params y₂) →
    I.φ_dom.Realize (Sum.elim params z₁) → I.φ_dom.Realize (Sum.elim params z₂) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x₁ x₂)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim y₁ y₂)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim z₁ z₂)) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x₁ (Sum.elim y₁ z₁))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x₂ (Sum.elim y₂ z₂)))
  mul_tot : ∀ x y, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    ∃ z, I.φ_dom.Realize (Sum.elim params z) ∧
      I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y z)))
  mul_func : ∀ x y z₁ z₂, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z₁) → I.φ_dom.Realize (Sum.elim params z₂) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₁))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₂))) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim z₁ z₂))
  mul_congr : ∀ x₁ x₂ y₁ y₂ z₁ z₂,
    I.φ_dom.Realize (Sum.elim params x₁) → I.φ_dom.Realize (Sum.elim params x₂) →
    I.φ_dom.Realize (Sum.elim params y₁) → I.φ_dom.Realize (Sum.elim params y₂) →
    I.φ_dom.Realize (Sum.elim params z₁) → I.φ_dom.Realize (Sum.elim params z₂) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim x₁ x₂)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim y₁ y₂)) →
    I.φ_eq.Realize (Sum.elim params (Sum.elim z₁ z₂)) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x₁ (Sum.elim y₁ z₁))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x₂ (Sum.elim y₂ z₂)))
  add_comm : ∀ x y z, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y z))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim y (Sum.elim x z)))
  add_assoc : ∀ x y z xy yz w,
    I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) → I.φ_dom.Realize (Sum.elim params xy) →
    I.φ_dom.Realize (Sum.elim params yz) → I.φ_dom.Realize (Sum.elim params w) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y xy))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim xy (Sum.elim z w))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim y (Sum.elim z yz))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim yz w)))
  mul_comm : ∀ x y z, I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y z))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim y (Sum.elim x z)))
  mul_assoc : ∀ x y z xy yz w,
    I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) → I.φ_dom.Realize (Sum.elim params xy) →
    I.φ_dom.Realize (Sum.elim params yz) → I.φ_dom.Realize (Sum.elim params w) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y xy))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim xy (Sum.elim z w))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim y (Sum.elim z yz))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim yz w)))
  left_distrib : ∀ x y z yz xy xz w,
    I.φ_dom.Realize (Sum.elim params x) → I.φ_dom.Realize (Sum.elim params y) →
    I.φ_dom.Realize (Sum.elim params z) → I.φ_dom.Realize (Sum.elim params yz) →
    I.φ_dom.Realize (Sum.elim params xy) → I.φ_dom.Realize (Sum.elim params xz) →
    I.φ_dom.Realize (Sum.elim params w) →
    I.φ_add.Realize (Sum.elim params (Sum.elim y (Sum.elim z yz))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim yz w))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y xy))) →
    I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim z xz))) →
    I.φ_add.Realize (Sum.elim params (Sum.elim xy (Sum.elim xz w)))
  exists_zero_one : ∃ z₀ z₁,
    I.φ_dom.Realize (Sum.elim params z₀) ∧ I.φ_dom.Realize (Sum.elim params z₁) ∧
    ¬ I.φ_eq.Realize (Sum.elim params (Sum.elim z₀ z₁)) ∧
    (∀ x, I.φ_dom.Realize (Sum.elim params x) →
      I.φ_add.Realize (Sum.elim params (Sum.elim z₀ (Sum.elim x x)))) ∧
    (∀ x, I.φ_dom.Realize (Sum.elim params x) →
      I.φ_mul.Realize (Sum.elim params (Sum.elim z₁ (Sum.elim x x)))) ∧
    (∀ x, I.φ_dom.Realize (Sum.elim params x) →
      ∃ y, I.φ_dom.Realize (Sum.elim params y) ∧
        I.φ_add.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₀)))) ∧
    (∀ x, I.φ_dom.Realize (Sum.elim params x) →
      ¬ I.φ_eq.Realize (Sum.elim params (Sum.elim x z₀)) →
      ∃ y, I.φ_dom.Realize (Sum.elim params y) ∧
        I.φ_mul.Realize (Sum.elim params (Sum.elim x (Sum.elim y z₁))))

/-- Any surjective realization onto an actual `Field K` produces a `ValidFieldInterp`. -/
private lemma validFieldInterp_of_field {p d : ℕ} (I : FieldInterpData p d)
    {M : Type*} [Group M] (params : Fin p → M)
    {K : Type*} [Field K]
    (π : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} → K)
    (hsurj : Function.Surjective π)
    (heq : ∀ x y, π x = π y ↔ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1)))
    (hadd : ∀ x y z, π x + π y = π z ↔
      I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmul : ∀ x y z, π x * π y = π z ↔
      I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) :
    ValidFieldInterp I M params where
  eq_refl := fun x hx => (heq ⟨x, hx⟩ ⟨x, hx⟩).1 rfl
  eq_symm := fun x y hx hy h => (heq ⟨y, hy⟩ ⟨x, hx⟩).1 ((heq ⟨x, hx⟩ ⟨y, hy⟩).2 h).symm
  eq_trans := fun x y z hx hy hz h1 h2 =>
    (heq ⟨x, hx⟩ ⟨z, hz⟩).1 (((heq ⟨x, hx⟩ ⟨y, hy⟩).2 h1).trans ((heq ⟨y, hy⟩ ⟨z, hz⟩).2 h2))
  add_tot := fun x y hx hy => by
    rcases hsurj (π ⟨x, hx⟩ + π ⟨y, hy⟩) with ⟨z, hz⟩
    exact ⟨z.1, z.2, (hadd ⟨x, hx⟩ ⟨y, hy⟩ z).1 hz.symm⟩
  add_func := fun x y z₁ z₂ hx hy hz₁ hz₂ h1 h2 =>
    (heq ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩).1
      (((hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨z₁, hz₁⟩).2 h1).symm.trans ((hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨z₂, hz₂⟩).2 h2))
  add_congr := fun x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ hxe hye hze ha => by
    have h1 := (heq ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).2 hxe
    have h2 := (heq ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).2 hye
    have h3 := (heq ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩).2 hze
    have h4 := (hadd ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ ⟨z₁, hz₁⟩).2 ha
    exact (hadd ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ ⟨z₂, hz₂⟩).1 (by rw [← h1, ← h2, ← h3, h4])
  mul_tot := fun x y hx hy => by
    rcases hsurj (π ⟨x, hx⟩ * π ⟨y, hy⟩) with ⟨z, hz⟩
    exact ⟨z.1, z.2, (hmul ⟨x, hx⟩ ⟨y, hy⟩ z).1 hz.symm⟩
  mul_func := fun x y z₁ z₂ hx hy hz₁ hz₂ h1 h2 =>
    (heq ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩).1
      (((hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨z₁, hz₁⟩).2 h1).symm.trans ((hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨z₂, hz₂⟩).2 h2))
  mul_congr := fun x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ hxe hye hze hm => by
    have h1 := (heq ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).2 hxe
    have h2 := (heq ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).2 hye
    have h3 := (heq ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩).2 hze
    have h4 := (hmul ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ ⟨z₁, hz₁⟩).2 hm
    exact (hmul ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ ⟨z₂, hz₂⟩).1 (by rw [← h1, ← h2, ← h3, h4])
  add_comm := fun x y z hx hy hz h =>
    (hadd ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩).1 (by rw [add_comm]; exact (hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).2 h)
  add_assoc := fun x y z xy yz w hx hy hz hxy hyz hw h1 h2 h3 => by
    have a1 := (hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨xy, hxy⟩).2 h1
    have a2 := (hadd ⟨xy, hxy⟩ ⟨z, hz⟩ ⟨w, hw⟩).2 h2
    have a3 := (hadd ⟨y, hy⟩ ⟨z, hz⟩ ⟨yz, hyz⟩).2 h3
    exact (hadd ⟨x, hx⟩ ⟨yz, hyz⟩ ⟨w, hw⟩).1 (by rw [← a3, ← add_assoc, a1, a2])
  mul_comm := fun x y z hx hy hz h =>
    (hmul ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩).1 (by rw [mul_comm]; exact (hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).2 h)
  mul_assoc := fun x y z xy yz w hx hy hz hxy hyz hw h1 h2 h3 => by
    have a1 := (hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨xy, hxy⟩).2 h1
    have a2 := (hmul ⟨xy, hxy⟩ ⟨z, hz⟩ ⟨w, hw⟩).2 h2
    have a3 := (hmul ⟨y, hy⟩ ⟨z, hz⟩ ⟨yz, hyz⟩).2 h3
    exact (hmul ⟨x, hx⟩ ⟨yz, hyz⟩ ⟨w, hw⟩).1 (by rw [← a3, ← mul_assoc, a1, a2])
  left_distrib := fun x y z yz xy xz w hx hy hz hyz hxy hxz hw h1 h2 h3 h4 => by
    have a1 := (hadd ⟨y, hy⟩ ⟨z, hz⟩ ⟨yz, hyz⟩).2 h1
    have a2 := (hmul ⟨x, hx⟩ ⟨yz, hyz⟩ ⟨w, hw⟩).2 h2
    have a3 := (hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨xy, hxy⟩).2 h3
    have a4 := (hmul ⟨x, hx⟩ ⟨z, hz⟩ ⟨xz, hxz⟩).2 h4
    exact (hadd ⟨xy, hxy⟩ ⟨xz, hxz⟩ ⟨w, hw⟩).1 (by rw [← a3, ← a4, ← left_distrib, a1, a2])
  exists_zero_one := by
    rcases hsurj 0 with ⟨z₀, hz₀⟩
    rcases hsurj 1 with ⟨z₁, hz₁⟩
    refine ⟨z₀.1, z₁.1, z₀.2, z₁.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro h01
      have := (heq z₀ z₁).2 h01
      rw [hz₀, hz₁] at this
      exact zero_ne_one this
    · intro x hx
      exact (hadd z₀ ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hz₀, zero_add])
    · intro x hx
      exact (hmul z₁ ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hz₁, one_mul])
    · intro x hx
      rcases hsurj (-π ⟨x, hx⟩) with ⟨y, hy⟩
      exact ⟨y.1, y.2, (hadd ⟨x, hx⟩ y z₀).1 (by rw [hy, hz₀, add_neg_cancel])⟩
    · intro x hx hne
      have hx0 : π ⟨x, hx⟩ ≠ 0 := by
        intro h0
        exact hne ((heq ⟨x, hx⟩ z₀).1 (h0.trans hz₀.symm))
      rcases hsurj (π ⟨x, hx⟩)⁻¹ with ⟨y, hy⟩
      exact ⟨y.1, y.2, (hmul ⟨x, hx⟩ y z₁).1 (by rw [hy, hz₁, mul_inv_cancel₀ hx0])⟩

/-- Helper to reference tuple `i : Fin k` in `α ⊕ (Fin k × Fin d)`. -/
private def tv {α : Type} {k d : ℕ} (i : Fin k) : Fin d → (α ⊕ (Fin k × Fin d)) :=
  fun j => Sum.inr (i, j)

/-- Transfer `ValidFieldInterp` along ANY elementary embedding `f : M ↪ₑ[groupLanguage] G`. -/
private lemma validFieldInterp_transfer {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (params : Fin p → M)
    (hM : ValidFieldInterp I M params) :
    ValidFieldInterp I G (f ∘ params) := by
  -- Helper: transfer any Formula (Fin p) from M to G
  have tr : ∀ ψ : groupLanguage.Formula (Fin p), ψ.Realize params → ψ.Realize (f ∘ params) :=
    fun ψ h => (f.map_formula ψ params).2 h
  refine
    { eq_refl := ?_
      eq_symm := ?_
      eq_trans := ?_
      add_tot := ?_
      add_func := ?_
      add_congr := ?_
      mul_tot := ?_
      mul_func := ?_
      mul_congr := ?_
      add_comm := ?_
      add_assoc := ?_
      mul_comm := ?_
      mul_assoc := ?_
      left_distrib := ?_
      exists_zero_one := ?_ }
  · let ψ := fAllTuples 1 d (relDom I Sum.inl (tv 0) ⟹ relEq I Sum.inl (tv 0) (tv 0))
    have hG := tr ψ ((realize_fAllTuples 1 d _ _).2 fun xs => by
      simp only [realize_imp', realize_relDom, realize_relEq]
      exact hM.eq_refl (xs 0))
    intro x hx
    have h := (realize_fAllTuples 1 d _ _).1 hG (fun _ => x)
    simp only [realize_imp', realize_relDom, realize_relEq] at h
    exact h hx
  · let ψ := fAllTuples 2 d
      ((relDom I Sum.inl (tv 0) ⊓ relDom I Sum.inl (tv 1) ⊓ relEq I Sum.inl (tv 0) (tv 1)) ⟹
        relEq I Sum.inl (tv 1) (tv 0))
    have hG := tr ψ ((realize_fAllTuples 2 d _ _).2 fun xs => by
      simp only [realize_imp', realize_inf',
        realize_relDom, realize_relEq]
      rintro ⟨⟨h0, h1⟩, he⟩
      exact hM.eq_symm (xs 0) (xs 1) h0 h1 he)
    intro x y hx hy he
    have h := (realize_fAllTuples 2 d _ _).1 hG ![x, y]
    simp only [realize_imp', realize_inf',
      realize_relDom, realize_relEq] at h
    exact h ⟨⟨hx, hy⟩, he⟩
  · let ψ := fAllTuples 3 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relEq I Sum.inl (tv 0) (tv 1), relEq I Sum.inl (tv 1) (tv 2)]) ⟹
        relEq I Sum.inl (tv 0) (tv 2))
    have hG := tr ψ ((realize_fAllTuples 3 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEq]
      rintro ⟨h0, h1, h2, h01, h12⟩
      exact hM.eq_trans (xs 0) (xs 1) (xs 2) h0 h1 h2 h01 h12)
    intro x y z hx hy hz hxy hyz
    have h := (realize_fAllTuples 3 d _ _).1 hG ![x, y, z]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEq] at h
    exact h ⟨hx, hy, hz, hxy, hyz⟩
  · let ψ := fAllTuples 2 d
      ((relDom I Sum.inl (tv 0) ⊓ relDom I Sum.inl (tv 1)) ⟹
        fExFin (k := d)
          (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
            relAdd I (Sum.inl ∘ Sum.inl) (Sum.inl ∘ tv 0) (Sum.inl ∘ tv 1) Sum.inr))
    have hG := tr ψ ((realize_fAllTuples 2 d _ _).2 fun xs => by
      simp only [realize_imp', realize_inf',
        realize_relDom, realize_fExFin, realize_relAdd]
      rintro ⟨h0, h1⟩
      rcases hM.add_tot (xs 0) (xs 1) h0 h1 with ⟨z, hz, ha⟩
      exact ⟨z, hz, ha⟩)
    intro x y hx hy
    have h := (realize_fAllTuples 2 d _ _).1 hG ![x, y]
    simp only [realize_imp', realize_inf',
      realize_relDom, realize_fExFin, realize_relAdd] at h
    exact h ⟨hx, hy⟩
  · let ψ := fAllTuples 4 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1),
                  relDom I Sum.inl (tv 2), relDom I Sum.inl (tv 3),
                  relAdd I Sum.inl (tv 0) (tv 1) (tv 2),
                  relAdd I Sum.inl (tv 0) (tv 1) (tv 3)]) ⟹
        relEq I Sum.inl (tv 2) (tv 3))
    have hG := tr ψ ((realize_fAllTuples 4 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
        realize_relEq]
      rintro ⟨h0, h1, h2, h3, ha1, ha2⟩
      exact hM.add_func (xs 0) (xs 1) (xs 2) (xs 3) h0 h1 h2 h3 ha1 ha2)
    intro x y z₁ z₂ hx hy hz₁ hz₂ ha1 ha2
    have h := (realize_fAllTuples 4 d _ _).1 hG ![x, y, z₁, z₂]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
      realize_relEq] at h
    exact h ⟨hx, hy, hz₁, hz₂, ha1, ha2⟩
  · let ψ := fAllTuples 6 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1),
                  relDom I Sum.inl (tv 2), relDom I Sum.inl (tv 3),
                  relDom I Sum.inl (tv 4), relDom I Sum.inl (tv 5),
                  relEq I Sum.inl (tv 0) (tv 1), relEq I Sum.inl (tv 2) (tv 3),
                  relEq I Sum.inl (tv 4) (tv 5), relAdd I Sum.inl (tv 0) (tv 2) (tv 4)]) ⟹
        relAdd I Sum.inl (tv 1) (tv 3) (tv 5))
    have hG := tr ψ ((realize_fAllTuples 6 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
        realize_relEq]
      rintro ⟨h0, h1, h2, h3, h4, h5, he0, he2, he4, ha⟩
      exact hM.add_congr (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) h0 h1 h2 h3 h4 h5 he0 he2 he4 ha)
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ he1 he2 he3 ha
    have h := (realize_fAllTuples 6 d _ _).1 hG ![x₁, x₂, y₁, y₂, z₁, z₂]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
      realize_relEq] at h
    exact h ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, he1, he2, he3, ha⟩
  · let ψ := fAllTuples 2 d
      ((relDom I Sum.inl (tv 0) ⊓ relDom I Sum.inl (tv 1)) ⟹
        fExFin (k := d)
          (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
            relMul I (Sum.inl ∘ Sum.inl) (Sum.inl ∘ tv 0) (Sum.inl ∘ tv 1) Sum.inr))
    have hG := tr ψ ((realize_fAllTuples 2 d _ _).2 fun xs => by
      simp only [realize_imp', realize_inf',
        realize_relDom, realize_fExFin, realize_relMul]
      rintro ⟨h0, h1⟩
      rcases hM.mul_tot (xs 0) (xs 1) h0 h1 with ⟨z, hz, hm⟩
      exact ⟨z, hz, hm⟩)
    intro x y hx hy
    have h := (realize_fAllTuples 2 d _ _).1 hG ![x, y]
    simp only [realize_imp', realize_inf',
      realize_relDom, realize_fExFin, realize_relMul] at h
    exact h ⟨hx, hy⟩
  · let ψ := fAllTuples 4 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1),
                  relDom I Sum.inl (tv 2), relDom I Sum.inl (tv 3),
                  relMul I Sum.inl (tv 0) (tv 1) (tv 2),
                  relMul I Sum.inl (tv 0) (tv 1) (tv 3)]) ⟹
        relEq I Sum.inl (tv 2) (tv 3))
    have hG := tr ψ ((realize_fAllTuples 4 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul,
        realize_relEq]
      rintro ⟨h0, h1, h2, h3, hm1, hm2⟩
      exact hM.mul_func (xs 0) (xs 1) (xs 2) (xs 3) h0 h1 h2 h3 hm1 hm2)
    intro x y z₁ z₂ hx hy hz₁ hz₂ hm1 hm2
    have h := (realize_fAllTuples 4 d _ _).1 hG ![x, y, z₁, z₂]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul,
      realize_relEq] at h
    exact h ⟨hx, hy, hz₁, hz₂, hm1, hm2⟩
  · let ψ := fAllTuples 6 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1),
                  relDom I Sum.inl (tv 2), relDom I Sum.inl (tv 3),
                  relDom I Sum.inl (tv 4), relDom I Sum.inl (tv 5),
                  relEq I Sum.inl (tv 0) (tv 1), relEq I Sum.inl (tv 2) (tv 3),
                  relEq I Sum.inl (tv 4) (tv 5), relMul I Sum.inl (tv 0) (tv 2) (tv 4)]) ⟹
        relMul I Sum.inl (tv 1) (tv 3) (tv 5))
    have hG := tr ψ ((realize_fAllTuples 6 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul,
        realize_relEq]
      rintro ⟨h0, h1, h2, h3, h4, h5, he0, he2, he4, hm⟩
      exact hM.mul_congr (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) h0 h1 h2 h3 h4 h5 he0 he2 he4 hm)
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ he1 he2 he3 hm
    have h := (realize_fAllTuples 6 d _ _).1 hG ![x₁, x₂, y₁, y₂, z₁, z₂]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul,
      realize_relEq] at h
    exact h ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, he1, he2, he3, hm⟩
  · let ψ := fAllTuples 3 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relAdd I Sum.inl (tv 0) (tv 1) (tv 2)]) ⟹
        relAdd I Sum.inl (tv 1) (tv 0) (tv 2))
    have hG := tr ψ ((realize_fAllTuples 3 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd]
      rintro ⟨h0, h1, h2, ha⟩
      exact hM.add_comm (xs 0) (xs 1) (xs 2) h0 h1 h2 ha)
    intro x y z hx hy hz ha
    have h := (realize_fAllTuples 3 d _ _).1 hG ![x, y, z]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd] at h
    exact h ⟨hx, hy, hz, ha⟩
  · let ψ := fAllTuples 6 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relDom I Sum.inl (tv 3), relDom I Sum.inl (tv 4), relDom I Sum.inl (tv 5),
                  relAdd I Sum.inl (tv 0) (tv 1) (tv 3),
                  relAdd I Sum.inl (tv 3) (tv 2) (tv 5),
                  relAdd I Sum.inl (tv 1) (tv 2) (tv 4)]) ⟹
        relAdd I Sum.inl (tv 0) (tv 4) (tv 5))
    have hG := tr ψ ((realize_fAllTuples 6 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd]
      rintro ⟨h0, h1, h2, h3, h4, h5, ha1, ha2, ha3⟩
      exact hM.add_assoc (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) h0 h1 h2 h3 h4 h5 ha1 ha2 ha3)
    intro x y z xy yz w hx hy hz hxy hyz hw h1 h2 h3
    have h := (realize_fAllTuples 6 d _ _).1 hG ![x, y, z, xy, yz, w]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd] at h
    exact h ⟨hx, hy, hz, hxy, hyz, hw, h1, h2, h3⟩
  · let ψ := fAllTuples 3 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relMul I Sum.inl (tv 0) (tv 1) (tv 2)]) ⟹
        relMul I Sum.inl (tv 1) (tv 0) (tv 2))
    have hG := tr ψ ((realize_fAllTuples 3 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul]
      rintro ⟨h0, h1, h2, hm⟩
      exact hM.mul_comm (xs 0) (xs 1) (xs 2) h0 h1 h2 hm)
    intro x y z hx hy hz hm
    have h := (realize_fAllTuples 3 d _ _).1 hG ![x, y, z]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul] at h
    exact h ⟨hx, hy, hz, hm⟩
  · let ψ := fAllTuples 6 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relDom I Sum.inl (tv 3), relDom I Sum.inl (tv 4), relDom I Sum.inl (tv 5),
                  relMul I Sum.inl (tv 0) (tv 1) (tv 3),
                  relMul I Sum.inl (tv 3) (tv 2) (tv 5),
                  relMul I Sum.inl (tv 1) (tv 2) (tv 4)]) ⟹
        relMul I Sum.inl (tv 0) (tv 4) (tv 5))
    have hG := tr ψ ((realize_fAllTuples 6 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul]
      rintro ⟨h0, h1, h2, h3, h4, h5, hm1, hm2, hm3⟩
      exact hM.mul_assoc (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) h0 h1 h2 h3 h4 h5 hm1 hm2 hm3)
    intro x y z xy yz w hx hy hz hxy hyz hw h1 h2 h3
    have h := (realize_fAllTuples 6 d _ _).1 hG ![x, y, z, xy, yz, w]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relMul] at h
    exact h ⟨hx, hy, hz, hxy, hyz, hw, h1, h2, h3⟩
  · let ψ := fAllTuples 7 d
      ((fListAnd [relDom I Sum.inl (tv 0), relDom I Sum.inl (tv 1), relDom I Sum.inl (tv 2),
                  relDom I Sum.inl (tv 3), relDom I Sum.inl (tv 4), relDom I Sum.inl (tv 5),
                  relDom I Sum.inl (tv 6),
                  relAdd I Sum.inl (tv 1) (tv 2) (tv 3),
                  relMul I Sum.inl (tv 0) (tv 3) (tv 6),
                  relMul I Sum.inl (tv 0) (tv 1) (tv 4),
                  relMul I Sum.inl (tv 0) (tv 2) (tv 5)]) ⟹
        relAdd I Sum.inl (tv 4) (tv 5) (tv 6))
    have hG := tr ψ ((realize_fAllTuples 7 d _ _).2 fun xs => by
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
        realize_relMul]
      rintro ⟨h0, h1, h2, h3, h4, h5, h6, ha1, hm1, hm2, hm3⟩
      exact hM.left_distrib (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)
        h0 h1 h2 h3 h4 h5 h6 ha1 hm1 hm2 hm3)
    intro x y z yz xy xz w hx hy hz hyz hxy hxz hw h1 h2 h3 h4
    have h := (realize_fAllTuples 7 d _ _).1 hG ![x, y, z, yz, xy, xz, w]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relAdd,
      realize_relMul] at h
    exact h ⟨hx, hy, hz, hyz, hxy, hxz, hw, h1, h2, h3, h4⟩
  · let ψ := fExTuples 2 d
      (fListAnd
        [relDom I Sum.inl (tv 0),
         relDom I Sum.inl (tv 1),
         ∼(relEq I Sum.inl (tv 0) (tv 1)),
         fAllFin (k := d)
           (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⟹
             relAdd I (Sum.inl ∘ Sum.inl) (Sum.inl ∘ tv 0) Sum.inr Sum.inr),
         fAllFin (k := d)
           (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⟹
             relMul I (Sum.inl ∘ Sum.inl) (Sum.inl ∘ tv 1) Sum.inr Sum.inr),
         fAllFin (k := d)
           (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⟹
             fExFin (k := d)
               (relDom I (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr ⊓
                 relAdd I (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr
                   (Sum.inl ∘ Sum.inl ∘ tv 0))),
         fAllFin (k := d)
           ((relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
             ∼(relEq I (Sum.inl ∘ Sum.inl) Sum.inr (Sum.inl ∘ tv 0))) ⟹
             fExFin (k := d)
               (relDom I (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr ⊓
                 relMul I (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr
                   (Sum.inl ∘ Sum.inl ∘ tv 1)))])
    have hM_sat : ψ.Realize params := by
      rw [realize_fExTuples]
      rcases hM.exists_zero_one with ⟨z₀, z₁, hz₀, hz₁, hne, h0add, h1mul, hneg, hinv⟩
      refine ⟨![z₀, z₁], ?_⟩
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_not', realize_imp',
        realize_inf', realize_relDom, realize_relEq, realize_fAllFin,
        realize_fExFin, realize_relAdd, realize_relMul]
      exact ⟨hz₀, hz₁, hne, h0add, h1mul, hneg, fun x ⟨hx, hnx⟩ => hinv x hx hnx⟩
    have hG := tr ψ hM_sat
    rw [realize_fExTuples] at hG
    rcases hG with ⟨zs, hzs⟩
    simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, realize_not', realize_imp',
      realize_inf', realize_relDom, realize_relEq, realize_fAllFin,
      realize_fExFin, realize_relAdd, realize_relMul] at hzs
    rcases hzs with ⟨hz₀, hz₁, hne, h0add, h1mul, hneg, hinv⟩
    exact ⟨zs 0, zs 1, hz₀, hz₁, hne, h0add, h1mul, hneg, fun x hx hnx => hinv x ⟨hx, hnx⟩⟩

/-- Construct an actual `Field` on the quotient of `Dom(G)` from `ValidFieldInterp`. -/
private lemma exists_quotient_field_of_valid {p d : ℕ} (I : FieldInterpData p d)
    {G : Type u} [Group G] (params : Fin p → G) (hV : ValidFieldInterp I G params) :
    ∃ (K : Type u) (_ : Field K)
      (π : {x : Fin d → G // I.φ_dom.Realize (Sum.elim params x)} → K),
      Function.Surjective π ∧
      (∀ x y, π x = π y ↔ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1))) ∧
      (∀ x y z, π x + π y = π z ↔
        I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ x y z, π x * π y = π z ↔
        I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) := by
  classical
  let Dom := {x : Fin d → G // I.φ_dom.Realize (Sum.elim params x)}
  let setoid : Setoid Dom :=
    { r := fun x y => I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1))
      iseqv :=
        { refl := fun x => hV.eq_refl x.1 x.2
          symm := fun {x y} h => hV.eq_symm x.1 y.1 x.2 y.2 h
          trans := fun {x y z} h1 h2 => hV.eq_trans x.1 y.1 z.1 x.2 y.2 z.2 h1 h2 } }
  let K : Type u := Quotient setoid
  let π : Dom → K := Quotient.mk setoid
  have hπ_eq : ∀ x y : Dom, π x = π y ↔ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1)) :=
    fun x y => Quotient.eq (r := setoid)
  have hπ_surj : Function.Surjective π := Quotient.mk_surjective
  -- Operations on Dom via Classical.choose
  let addDom (x y : Dom) : Dom :=
    ⟨Classical.choose (hV.add_tot x.1 y.1 x.2 y.2),
      (Classical.choose_spec (hV.add_tot x.1 y.1 x.2 y.2)).1⟩
  have haddDom : ∀ x y : Dom,
      I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 (addDom x y).1))) :=
    fun x y => (Classical.choose_spec (hV.add_tot x.1 y.1 x.2 y.2)).2
  let mulDom (x y : Dom) : Dom :=
    ⟨Classical.choose (hV.mul_tot x.1 y.1 x.2 y.2),
      (Classical.choose_spec (hV.mul_tot x.1 y.1 x.2 y.2)).1⟩
  have hmulDom : ∀ x y : Dom,
      I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 (mulDom x y).1))) :=
    fun x y => (Classical.choose_spec (hV.mul_tot x.1 y.1 x.2 y.2)).2
  let addK : K → K → K := Quotient.lift₂ (fun x y => π (addDom x y)) fun x₁ y₁ x₂ y₂ hx hy => by
    apply (hπ_eq _ _).2
    have h1 := haddDom x₁ y₁
    have h2 := haddDom x₂ y₂
    have h1' := hV.add_congr x₁.1 x₂.1 y₁.1 y₂.1 (addDom x₁ y₁).1 (addDom x₁ y₁).1
      x₁.2 x₂.2 y₁.2 y₂.2 (addDom x₁ y₁).2 (addDom x₁ y₁).2 hx hy
      (hV.eq_refl _ (addDom x₁ y₁).2) h1
    exact hV.add_func x₂.1 y₂.1 (addDom x₁ y₁).1 (addDom x₂ y₂).1
      x₂.2 y₂.2 (addDom x₁ y₁).2 (addDom x₂ y₂).2 h1' h2
  let mulK : K → K → K := Quotient.lift₂ (fun x y => π (mulDom x y)) fun x₁ y₁ x₂ y₂ hx hy => by
    apply (hπ_eq _ _).2
    have h1 := hmulDom x₁ y₁
    have h2 := hmulDom x₂ y₂
    have h1' := hV.mul_congr x₁.1 x₂.1 y₁.1 y₂.1 (mulDom x₁ y₁).1 (mulDom x₁ y₁).1
      x₁.2 x₂.2 y₁.2 y₂.2 (mulDom x₁ y₁).2 (mulDom x₁ y₁).2 hx hy
      (hV.eq_refl _ (mulDom x₁ y₁).2) h1
    exact hV.mul_func x₂.1 y₂.1 (mulDom x₁ y₁).1 (mulDom x₂ y₂).1
      x₂.2 y₂.2 (mulDom x₁ y₁).2 (mulDom x₂ y₂).2 h1' h2
  have haddK_iff : ∀ x y z : Dom,
      addK (π x) (π y) = π z ↔ I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))) := by
    intro x y z
    change π (addDom x y) = π z ↔ _
    rw [hπ_eq]
    constructor
    · intro he
      exact hV.add_congr x.1 x.1 y.1 y.1 (addDom x y).1 z.1 x.2 x.2 y.2 y.2 (addDom x y).2 z.2
        (hV.eq_refl x.1 x.2) (hV.eq_refl y.1 y.2) he (haddDom x y)
    · intro ha
      exact hV.add_func x.1 y.1 (addDom x y).1 z.1 x.2 y.2 (addDom x y).2 z.2 (haddDom x y) ha
  have hmulK_iff : ∀ x y z : Dom,
      mulK (π x) (π y) = π z ↔ I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))) := by
    intro x y z
    change π (mulDom x y) = π z ↔ _
    rw [hπ_eq]
    constructor
    · intro he
      exact hV.mul_congr x.1 x.1 y.1 y.1 (mulDom x y).1 z.1 x.2 x.2 y.2 y.2 (mulDom x y).2 z.2
        (hV.eq_refl x.1 x.2) (hV.eq_refl y.1 y.2) he (hmulDom x y)
    · intro hm
      exact hV.mul_func x.1 y.1 (mulDom x y).1 z.1 x.2 y.2 (mulDom x y).2 z.2 (hmulDom x y) hm
  rcases hV.exists_zero_one with ⟨z₀_raw, z₁_raw, hz₀, hz₁, h01_raw, h0add, h1mul, hneg_ex, hinv_ex⟩
  let z₀ : Dom := ⟨z₀_raw, hz₀⟩
  let z₁ : Dom := ⟨z₁_raw, hz₁⟩
  let zeroK : K := π z₀
  let oneK : K := π z₁
  have hadd_comm : ∀ a b : K, addK a b = addK b a := by
    intro a b
    rcases hπ_surj a with ⟨x, rfl⟩
    rcases hπ_surj b with ⟨y, rfl⟩
    exact (haddK_iff y x (addDom x y)).2 (hV.add_comm x.1 y.1 (addDom x y).1 x.2 y.2 (addDom x y).2 (haddDom x y)) |>.symm
  have hadd_assoc : ∀ a b c : K, addK (addK a b) c = addK a (addK b c) := by
    intro a b c
    rcases hπ_surj a with ⟨x, rfl⟩
    rcases hπ_surj b with ⟨y, rfl⟩
    rcases hπ_surj c with ⟨z, rfl⟩
    let xy := addDom x y
    let yz := addDom y z
    let w := addDom xy z
    have h1 := haddDom x y
    have h2 := haddDom xy z
    have h3 := haddDom y z
    have h4 := hV.add_assoc x.1 y.1 z.1 xy.1 yz.1 w.1 x.2 y.2 z.2 xy.2 yz.2 w.2 h1 h2 h3
    exact ((haddK_iff x yz w).2 h4).symm
  have hzero_add : ∀ a : K, addK zeroK a = a := by
    intro a; rcases hπ_surj a with ⟨x, rfl⟩
    exact (haddK_iff z₀ x x).2 (h0add x.1 x.2)
  have hadd_zero : ∀ a : K, addK a zeroK = a := fun a => (hadd_comm a zeroK).trans (hzero_add a)
  have hneg_exists : ∀ a : K, ∃ b : K, addK a b = zeroK := by
    intro a; rcases hπ_surj a with ⟨x, rfl⟩
    rcases hneg_ex x.1 x.2 with ⟨y, hy, ha⟩
    exact ⟨π ⟨y, hy⟩, (haddK_iff x ⟨y, hy⟩ z₀).2 ha⟩
  let negK (a : K) : K := Classical.choose (hneg_exists a)
  have hadd_neg : ∀ a : K, addK a (negK a) = zeroK := fun a => Classical.choose_spec (hneg_exists a)
  have hneg_add : ∀ a : K, addK (negK a) a = zeroK := fun a => (hadd_comm _ _).trans (hadd_neg a)
  have hmul_comm : ∀ a b : K, mulK a b = mulK b a := by
    intro a b
    rcases hπ_surj a with ⟨x, rfl⟩
    rcases hπ_surj b with ⟨y, rfl⟩
    exact ((hmulK_iff y x (mulDom x y)).2
      (hV.mul_comm x.1 y.1 (mulDom x y).1 x.2 y.2 (mulDom x y).2 (hmulDom x y))).symm
  have hmul_assoc : ∀ a b c : K, mulK (mulK a b) c = mulK a (mulK b c) := by
    intro a b c
    rcases hπ_surj a with ⟨x, rfl⟩
    rcases hπ_surj b with ⟨y, rfl⟩
    rcases hπ_surj c with ⟨z, rfl⟩
    let xy := mulDom x y
    let yz := mulDom y z
    let w := mulDom xy z
    have h4 := hV.mul_assoc x.1 y.1 z.1 xy.1 yz.1 w.1 x.2 y.2 z.2 xy.2 yz.2 w.2
      (hmulDom x y) (hmulDom xy z) (hmulDom y z)
    exact ((hmulK_iff x yz w).2 h4).symm
  have hone_mul : ∀ a : K, mulK oneK a = a := by
    intro a; rcases hπ_surj a with ⟨x, rfl⟩
    exact (hmulK_iff z₁ x x).2 (h1mul x.1 x.2)
  have hmul_one : ∀ a : K, mulK a oneK = a := fun a => (hmul_comm a oneK).trans (hone_mul a)
  have hleft_distrib : ∀ a b c : K, mulK a (addK b c) = addK (mulK a b) (mulK a c) := by
    intro a b c
    rcases hπ_surj a with ⟨x, rfl⟩
    rcases hπ_surj b with ⟨y, rfl⟩
    rcases hπ_surj c with ⟨z, rfl⟩
    let yz := addDom y z
    let xy := mulDom x y
    let xz := mulDom x z
    let w := mulDom x yz
    have h4 := hV.left_distrib x.1 y.1 z.1 yz.1 xy.1 xz.1 w.1 x.2 y.2 z.2 yz.2 xy.2 xz.2 w.2
      (haddDom y z) (hmulDom x yz) (hmulDom x y) (hmulDom x z)
    exact ((haddK_iff xy xz w).2 h4).symm
  have hright_distrib : ∀ a b c : K, mulK (addK a b) c = addK (mulK a c) (mulK b c) := fun a b c => by
    rw [hmul_comm, hleft_distrib, hmul_comm c a, hmul_comm c b]
  have hzero_mul : ∀ a : K, mulK zeroK a = zeroK := by
    intro a
    have h1 : addK (mulK zeroK a) (mulK zeroK a) = addK (mulK zeroK a) zeroK := by
      rw [← hright_distrib, hzero_add, hadd_zero]
    have h2 : addK (negK (mulK zeroK a)) (addK (mulK zeroK a) (mulK zeroK a)) =
        addK (negK (mulK zeroK a)) (addK (mulK zeroK a) zeroK) := congrArg (addK _) h1
    rw [← hadd_assoc, ← hadd_assoc, hneg_add, hzero_add, hzero_add] at h2
    exact h2
  have hmul_zero : ∀ a : K, mulK a zeroK = zeroK := fun a => (hmul_comm a zeroK).trans (hzero_mul a)
  have hinv_exists : ∀ a : K, a ≠ zeroK → ∃ b : K, mulK a b = oneK := by
    intro a ha
    rcases hπ_surj a with ⟨x, rfl⟩
    have hne : ¬ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 z₀.1)) := fun he =>
      ha ((hπ_eq x z₀).2 he)
    rcases hinv_ex x.1 x.2 hne with ⟨y, hy, hm⟩
    exact ⟨π ⟨y, hy⟩, (hmulK_iff x ⟨y, hy⟩ z₁).2 hm⟩
  let invK (a : K) : K := if h : a = zeroK then zeroK else Classical.choose (hinv_exists a h)
  have hmul_inv : ∀ a : K, a ≠ zeroK → mulK a (invK a) = oneK := by
    intro a ha
    dsimp only [invK]
    rw [dif_neg ha]
    exact Classical.choose_spec (hinv_exists a ha)
  have hinv_zero : invK zeroK = zeroK := by dsimp only [invK]; rw [dif_pos rfl]
  have h01 : zeroK ≠ oneK := fun h => h01_raw ((hπ_eq z₀ z₁).1 h)
  let : Zero K := ⟨zeroK⟩
  let : Add K := ⟨addK⟩
  let : Neg K := ⟨negK⟩
  let : One K := ⟨oneK⟩
  let : Mul K := ⟨mulK⟩
  let instCR : CommRing K :=
    { add := addK
      add_assoc := hadd_assoc
      zero := zeroK
      zero_add := hzero_add
      add_zero := hadd_zero
      neg := negK
      neg_add_cancel := hneg_add
      add_comm := hadd_comm
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      mul := mulK
      mul_assoc := hmul_assoc
      one := oneK
      one_mul := hone_mul
      mul_one := hmul_one
      left_distrib := hleft_distrib
      right_distrib := hright_distrib
      zero_mul := hzero_mul
      mul_zero := hmul_zero
      mul_comm := hmul_comm }
  let instF : Field K :=
    { instCR with
      inv := invK
      exists_pair_ne := ⟨zeroK, oneK, h01⟩
      mul_inv_cancel := hmul_inv
      inv_zero := hinv_zero
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  exact ⟨K, instF, π, hπ_surj, hπ_eq, haddK_iff, hmulK_iff⟩

/-! ## Section 4: Horner Monic Root Compiler & `IsAlgClosed` Transfer -/

/-- Horner evaluation of a monic polynomial `X^m + ∑_{i < m} c i * X^i` at `r`. -/
private def horner {K : Type*} [CommRing K] : ∀ {m : ℕ}, (Fin m → K) → K → K
  | 0, _, _ => 1
  | _ + 1, c, r => horner (fun i => c i.succ) r * r + c 0

private lemma horner_eq_eval_of_monic {K : Type*} [CommRing K] :
    ∀ (m : ℕ) (P : Polynomial K), P.Monic → P.natDegree = m →
      ∀ r : K, horner (fun i : Fin m => P.coeff i) r = P.eval r
  | 0, P, hmon, hdeg, r => by
    have hP : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [horner, hP]
  | m + 1, P, hmon, hdeg, r => by
    rcases subsingleton_or_nontrivial K with hsub | hnt
    · exact Subsingleton.elim _ _
    let Q : Polynomial K := P.divX
    have hP_eq : P = Q * Polynomial.X + Polynomial.C (P.coeff 0) := by
      simpa [Q] using (Polynomial.divX_mul_X_add P).symm
    have hQ_coeff : ∀ i : ℕ, Q.coeff i = P.coeff (i + 1) := fun i => Polynomial.coeff_divX
    have hQ_deg : Q.natDegree = m := by
      have h1 : Q.coeff m = 1 := by
        rw [hQ_coeff, ← hdeg]
        exact hmon.leadingCoeff
      have h2 : ∀ i > m, Q.coeff i = 0 := by
        intro i hi
        rw [hQ_coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.coeff_zero] at h1
        exact zero_ne_one h1
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => h2 i hi
      · by_contra hlt
        have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hlt)
        rw [h1] at this
        exact one_ne_zero this
    have hQ_mon : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff, ← hdeg]
      exact hmon.leadingCoeff
    have ih := horner_eq_eval_of_monic m Q hQ_mon hQ_deg r
    unfold horner
    have hc : (fun i : Fin m => P.coeff (i.succ : ℕ)) = (fun i : Fin m => Q.coeff (i : ℕ)) := by
      funext i; exact (hQ_coeff i).symm
    rw [hc, ih]
    conv_rhs => rw [hP_eq]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

/-- Simultaneous Horner evaluation formula compiler for a pair of interpreted fields `(M, K_M)` and `(G, K_G)`. -/
private lemma exists_horner_formula {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (paramsM : Fin p → M) (paramsG : Fin p → G)
    {KM : Type} [Field KM] (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)} → KM)
    (hsurjM : Function.Surjective πM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG] (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1)))) :
    ∀ m : ℕ, ∃ φ : groupLanguage.Formula (Fin p ⊕ ((Fin m × Fin d) ⊕ (Fin d ⊕ Fin d))),
      (∀ (c : Fin m → {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)})
         (r y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)}),
        φ.Realize (Sum.elim paramsM (Sum.elim (Function.uncurry fun i => (c i).1) (Sum.elim r.1 y.1))) ↔
          horner (fun i => πM (c i)) (πM r) = πM y) ∧
      (∀ (c : Fin m → {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)})
         (r y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)}),
        φ.Realize (Sum.elim paramsG (Sum.elim (Function.uncurry fun i => (c i).1) (Sum.elim r.1 y.1))) ↔
          horner (fun i => πG (c i)) (πG r) = πG y) := by
  intro m
  induction m with
  | zero =>
    let φ : groupLanguage.Formula (Fin p ⊕ ((Fin 0 × Fin d) ⊕ (Fin d ⊕ Fin d))) :=
      fIsOne I Sum.inl (fun j => Sum.inr (Sum.inr (Sum.inr j)))
    refine ⟨φ, ?_, ?_⟩
    · intro c r y
      dsimp only [φ]
      rw [realize_fIsOne]
      simp only [horner]
      constructor
      · rintro ⟨_, h1⟩
        rcases hsurjM 1 with ⟨u, hu⟩
        have hm := (hmulM y u u).2 (h1 u.1 u.2)
        rw [hu, mul_one] at hm
        exact hm.symm
      · intro hy
        refine ⟨y.2, fun x hx => (hmulM y ⟨x, hx⟩ ⟨x, hx⟩).1 ?_⟩
        rw [← hy, one_mul]
    · intro c r y
      dsimp only [φ]
      rw [realize_fIsOne]
      simp only [horner]
      constructor
      · rintro ⟨_, h1⟩
        rcases hsurjG 1 with ⟨u, hu⟩
        have hm := (hmulG y u u).2 (h1 u.1 u.2)
        rw [hu, mul_one] at hm
        exact hm.symm
      · intro hy
        refine ⟨y.2, fun x hx => (hmulG y ⟨x, hx⟩ ⟨x, hx⟩).1 ?_⟩
        rw [← hy, one_mul]
  | succ m ih =>
    rcases ih with ⟨φ_m, hM_m, hG_m⟩
    -- Context: α = Fin p ⊕ ((Fin (m+1) × Fin d) ⊕ (Fin d ⊕ Fin d)), add 2 existentials (u = 0, v = 1)
    let α := Fin p ⊕ ((Fin (m + 1) × Fin d) ⊕ (Fin d ⊕ Fin d))
    let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
    let c0 : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inl (0, j)))
    let rvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))
    let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))
    let uvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (0, j)
    let vvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (1, j)
    let tailMap : (Fin p ⊕ ((Fin m × Fin d) ⊕ (Fin d ⊕ Fin d))) → (α ⊕ (Fin 2 × Fin d))
      | Sum.inl i => pr i
      | Sum.inr (Sum.inl (i, j)) => Sum.inl (Sum.inr (Sum.inl (i.succ, j)))
      | Sum.inr (Sum.inr (Sum.inl j)) => rvar j
      | Sum.inr (Sum.inr (Sum.inr j)) => uvar j
    let φ : groupLanguage.Formula α :=
      fExTuples 2 d
        (fListAnd
          [relDom I pr uvar, relDom I pr vvar,
           Formula.relabel tailMap φ_m,
           relMul I pr uvar rvar vvar,
           relAdd I pr vvar c0 yvar])
    refine ⟨φ, ?_, ?_⟩
    · intro c r y
      dsimp only [φ]
      rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul, realize_relAdd, horner]
      constructor
      · rintro ⟨uv, hu, hv, hrec, hmul, hadd⟩
        have hu_eq : horner (fun i => πM (c i.succ)) (πM r) = πM ⟨uv 0, hu⟩ :=
          (hM_m (fun i => c i.succ) r ⟨uv 0, hu⟩).1 (by
            convert hrec using 1
            funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl)
        have hv_eq : πM ⟨uv 0, hu⟩ * πM r = πM ⟨uv 1, hv⟩ := (hmulM ⟨uv 0, hu⟩ r ⟨uv 1, hv⟩).2 hmul
        have hy_eq : πM ⟨uv 1, hv⟩ + πM (c 0) = πM y := (haddM ⟨uv 1, hv⟩ (c 0) y).2 hadd
        rw [hu_eq, hv_eq, hy_eq]
      · intro hval
        rcases hsurjM (horner (fun i => πM (c i.succ)) (πM r)) with ⟨u, hu⟩
        rcases hsurjM (πM u * πM r) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ?_, ?_⟩
        · convert (hM_m (fun i => c i.succ) r u).2 hu.symm using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl
        · exact (hmulM u r v).1 hv.symm
        · exact (haddM v (c 0) y).1 (by rw [hv, hu, hval])
    · intro c r y
      dsimp only [φ]
      rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul, realize_relAdd, horner]
      constructor
      · rintro ⟨uv, hu, hv, hrec, hmul, hadd⟩
        have hu_eq : horner (fun i => πG (c i.succ)) (πG r) = πG ⟨uv 0, hu⟩ :=
          (hG_m (fun i => c i.succ) r ⟨uv 0, hu⟩).1 (by
            convert hrec using 1
            funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl)
        have hv_eq : πG ⟨uv 0, hu⟩ * πG r = πG ⟨uv 1, hv⟩ := (hmulG ⟨uv 0, hu⟩ r ⟨uv 1, hv⟩).2 hmul
        have hy_eq : πG ⟨uv 1, hv⟩ + πG (c 0) = πG y := (haddG ⟨uv 1, hv⟩ (c 0) y).2 hadd
        rw [hu_eq, hv_eq, hy_eq]
      · intro hval
        rcases hsurjG (horner (fun i => πG (c i.succ)) (πG r)) with ⟨u, hu⟩
        rcases hsurjG (πG u * πG r) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ?_, ?_⟩
        · convert (hG_m (fun i => c i.succ) r u).2 hu.symm using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl
        · exact (hmulG u r v).1 hv.symm
        · exact (haddG v (c 0) y).1 (by rw [hv, hu, hval])

/-- Transfer `IsAlgClosed` from `KM` on `M` to `KG` on `G` along `f : M ↪ₑ[groupLanguage] G`. -/
private lemma isAlgClosed_transfer {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (params : Fin p → M)
    {KM : Type} [Field KM] [IsAlgClosed KM]
    (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} → KM)
    (hsurjM : Function.Surjective πM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG]
    (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1)))) :
    IsAlgClosed KG := by
  apply IsAlgClosed.of_exists_root
  intro P hmon hirr
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    exact hirr.not_isUnit (hP1 ▸ isUnit_one)
  set m := P.natDegree
  rcases exists_horner_formula I params (f ∘ params) πM hsurjM haddM hmulM πG hsurjG haddG hmulG m with
    ⟨φ_h, hM_h, hG_h⟩
  -- Sentence: ∀ c : Fin m → Dom, ∃ r y ∈ Dom, horner(c, r) = y ∧ IsZero(y)
  let α := Fin p ⊕ (Fin m × Fin d)
  let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
  let cvar : Fin m → Fin d → (α ⊕ (Fin 2 × Fin d)) := fun i j => Sum.inl (Sum.inr (i, j))
  let rvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (0, j)
  let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (1, j)
  let hMap : (Fin p ⊕ ((Fin m × Fin d) ⊕ (Fin d ⊕ Fin d))) → (α ⊕ (Fin 2 × Fin d))
    | Sum.inl i => pr i
    | Sum.inr (Sum.inl (i, j)) => cvar i j
    | Sum.inr (Sum.inr (Sum.inl j)) => rvar j
    | Sum.inr (Sum.inr (Sum.inr j)) => yvar j
  let allDomC : groupLanguage.Formula α :=
    fListAnd ((List.finRange m).map fun i => relDom I Sum.inl (fun j => Sum.inr (i, j)))
  let ψ : groupLanguage.Formula (Fin p) :=
    fAllTuples m d
      (allDomC ⟹
        fExTuples 2 d
          (fListAnd
            [relDom I pr rvar, relDom I pr yvar,
             Formula.relabel hMap φ_h, fIsZero I pr yvar]))
  have hM_sat : ψ.Realize params := by
    rw [realize_fAllTuples]
    intro cs
    simp only [allDomC, realize_imp', realize_fExTuples,
      realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      realize_relDom, Formula.realize_relabel, realize_fIsZero]
    intro hcs_all
    have hcs_dom : ∀ i : Fin m, I.φ_dom.Realize (Sum.elim params (cs i)) := by
      intro i
      have hmem : relDom I Sum.inl (fun j => Sum.inr (i, j)) ∈
          (List.finRange m).map (fun i => relDom I Sum.inl (fun j => Sum.inr (i, j))) :=
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      have := hcs_all _ hmem
      rw [realize_relDom] at this
      exact this
    let cDom : Fin m → {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} :=
      fun i => ⟨cs i, hcs_dom i⟩
    let PM : Polynomial KM := Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (πM (cDom i)) * Polynomial.X ^ (i : ℕ)
    have hPM_deg : PM.natDegree = m := by
      have hlt : (∑ i : Fin m, Polynomial.C (πM (cDom i)) * Polynomial.X ^ (i : ℕ)).natDegree < m ∨
          (∑ i : Fin m, Polynomial.C (πM (cDom i)) * Polynomial.X ^ (i : ℕ)) = 0 := by
        by_cases h0 : (∑ i : Fin m, Polynomial.C (πM (cDom i)) * Polynomial.X ^ (i : ℕ)) = 0
        · exact Or.inr h0
        · left
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨hdeg_pos, fun i _ => ?_⟩
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt
      have hX_deg : (Polynomial.X ^ m : Polynomial KM).natDegree = m := Polynomial.natDegree_X_pow m
      rcases hlt with hlt | h0
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hX_deg.symm ▸ hlt), hX_deg]
      · simp [PM, h0]
    have hPM_mon : PM.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hPM_deg]
      simp only [PM, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ite_true]
      have hsum0 : ∑ i : Fin m, (if m = (i : ℕ) then πM (cDom i) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg (ne_of_gt i.isLt)]
      rw [hsum0, add_zero]
    have hPM_coeff : ∀ i : Fin m, PM.coeff (i : ℕ) = πM (cDom i) := by
      intro i
      simp only [PM, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt i.isLt),
        zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg (fun heq => hji (Fin.ext heq.symm))]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hPM_deg_pos : PM.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hPM_mon.ne_zero, hPM_deg]
      exact_mod_cast ne_of_gt hdeg_pos
    rcases IsAlgClosed.exists_root PM hPM_deg_pos with ⟨r0, hr0⟩
    rcases hsurjM r0 with ⟨rDom, hrDom⟩
    rcases hsurjM 0 with ⟨yDom, hyDom⟩
    refine ⟨![rDom.1, yDom.1], rDom.2, yDom.2, ?_, yDom.2, ?_⟩
    · have heval : horner (fun i => πM (cDom i)) (πM rDom) = πM yDom := by
        have h1 := horner_eq_eval_of_monic m PM hPM_mon hPM_deg r0
        have hc_eq : (fun i : Fin m => PM.coeff (i : ℕ)) = (fun i : Fin m => πM (cDom i)) :=
          funext hPM_coeff
        rw [hc_eq] at h1
        rw [hrDom, hyDom, h1, hr0]
      convert (hM_h cDom rDom yDom).2 heval using 1
      funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl
    · intro x hx
      exact (haddM yDom ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hyDom, zero_add])
  have hG_sat := (f.map_formula ψ params).2 hM_sat
  rw [realize_fAllTuples] at hG_sat
  have hc_ex : ∀ i : Fin m, ∃ x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)},
      πG x = P.coeff i := fun i => hsurjG (P.coeff i)
  let cG : Fin m → {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} :=
    fun i => Classical.choose (hc_ex i)
  have hcG_spec : ∀ i : Fin m, πG (cG i) = P.coeff i := fun i => Classical.choose_spec (hc_ex i)
  have hG_inst := hG_sat (fun i => (cG i).1)
  simp only [allDomC, realize_imp', realize_fExTuples,
    realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_relDom, Formula.realize_relabel, realize_fIsZero] at hG_inst
  have hG_ex := hG_inst (by
    intro φ' hφ'
    rcases List.mem_map.1 hφ' with ⟨i, _, rfl⟩
    rw [realize_relDom]
    exact (cG i).2)
  rcases hG_ex with ⟨ry, hr, hy, hhorner, _, hy0⟩
  have hy_zero : πG ⟨ry 1, hy⟩ = 0 := by
    rcases hsurjG 0 with ⟨z0, hz0⟩
    have ha := (haddG ⟨ry 1, hy⟩ z0 z0).2 (hy0 z0.1 z0.2)
    rw [hz0, add_zero] at ha
    exact ha
  have hval := (hG_h cG ⟨ry 0, hr⟩ ⟨ry 1, hy⟩).1 (by
    convert hhorner using 1
    funext z; rcases z with _ | ((⟨_, _⟩) | (_ | _)) <;> rfl)
  refine ⟨πG ⟨ry 0, hr⟩, ?_⟩
  rw [← horner_eq_eval_of_monic m P hmon rfl (πG ⟨ry 0, hr⟩)]
  have hc_eq : (fun i : Fin m => P.coeff (i : ℕ)) = (fun i : Fin m => πG (cG i)) :=
    funext fun i => (hcG_spec i).symm
  rw [hc_eq, hval, hy_zero]

/-! ## Section 5: Matrix Representation, `MvPolynomial` Compiler, and Zariski-Closedness Transfer -/

/-- Simultaneous finite inner-product sum compiler `∑ j : Fin k, π (A j) * π (B j) = π y`. -/
private lemma exists_finDot_formula {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (paramsM : Fin p → M) (paramsG : Fin p → G)
    {KM : Type} [Field KM] (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)} → KM)
    (hsurjM : Function.Surjective πM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG] (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1)))) :
    ∀ k : ℕ, ∃ φ : groupLanguage.Formula (Fin p ⊕ ((Fin k × Fin d) ⊕ ((Fin k × Fin d) ⊕ Fin d))),
      (∀ (a b : Fin k → {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)})
         (y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)}),
        φ.Realize (Sum.elim paramsM
          (Sum.elim (Function.uncurry fun i => (a i).1)
            (Sum.elim (Function.uncurry fun i => (b i).1) y.1))) ↔
          (∑ i : Fin k, πM (a i) * πM (b i)) = πM y) ∧
      (∀ (a b : Fin k → {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)})
         (y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)}),
        φ.Realize (Sum.elim paramsG
          (Sum.elim (Function.uncurry fun i => (a i).1)
            (Sum.elim (Function.uncurry fun i => (b i).1) y.1))) ↔
          (∑ i : Fin k, πG (a i) * πG (b i)) = πG y) := by
  intro k
  induction k with
  | zero =>
    let φ : groupLanguage.Formula (Fin p ⊕ ((Fin 0 × Fin d) ⊕ ((Fin 0 × Fin d) ⊕ Fin d))) :=
      fIsZero I Sum.inl (fun j => Sum.inr (Sum.inr (Sum.inr j)))
    refine ⟨φ, ?_, ?_⟩
    · intro a b y
      dsimp only [φ]; rw [realize_fIsZero]; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      constructor
      · rintro ⟨_, h0⟩
        rcases hsurjM 0 with ⟨z0, hz0⟩
        have ha := (haddM y z0 z0).2 (h0 z0.1 z0.2)
        rw [hz0, add_zero] at ha; exact ha.symm
      · intro hy
        exact ⟨y.2, fun x hx => (haddM y ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [← hy, zero_add])⟩
    · intro a b y
      dsimp only [φ]; rw [realize_fIsZero]; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      constructor
      · rintro ⟨_, h0⟩
        rcases hsurjG 0 with ⟨z0, hz0⟩
        have ha := (haddG y z0 z0).2 (h0 z0.1 z0.2)
        rw [hz0, add_zero] at ha; exact ha.symm
      · intro hy
        exact ⟨y.2, fun x hx => (haddG y ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [← hy, zero_add])⟩
  | succ k ih =>
    rcases ih with ⟨φ_k, hM_k, hG_k⟩
    let α := Fin p ⊕ ((Fin (k + 1) × Fin d) ⊕ ((Fin (k + 1) × Fin d) ⊕ Fin d))
    let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
    let a0 : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inl (0, j)))
    let b0 : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inr (Sum.inl (0, j))))
    let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))
    let uvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (0, j)
    let vvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (1, j)
    let tailMap : (Fin p ⊕ ((Fin k × Fin d) ⊕ ((Fin k × Fin d) ⊕ Fin d))) → (α ⊕ (Fin 2 × Fin d))
      | Sum.inl i => pr i
      | Sum.inr (Sum.inl (i, j)) => Sum.inl (Sum.inr (Sum.inl (i.succ, j)))
      | Sum.inr (Sum.inr (Sum.inl (i, j))) => Sum.inl (Sum.inr (Sum.inr (Sum.inl (i.succ, j))))
      | Sum.inr (Sum.inr (Sum.inr j)) => vvar j
    let φ : groupLanguage.Formula α :=
      fExTuples 2 d
        (fListAnd
          [relDom I pr uvar, relDom I pr vvar,
           relMul I pr a0 b0 uvar,
           Formula.relabel tailMap φ_k,
           relAdd I pr uvar vvar yvar])
    refine ⟨φ, ?_, ?_⟩
    · intro a b y
      dsimp only [φ]
      rw [realize_fExTuples, Fin.sum_univ_succ]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul, realize_relAdd]
      constructor
      · rintro ⟨uv, hu, hv, hmul, hrec, hadd⟩
        have hu_eq : πM (a 0) * πM (b 0) = πM ⟨uv 0, hu⟩ := (hmulM (a 0) (b 0) ⟨uv 0, hu⟩).2 hmul
        have hv_eq : (∑ i : Fin k, πM (a i.succ) * πM (b i.succ)) = πM ⟨uv 1, hv⟩ :=
          (hM_k (fun i => a i.succ) (fun i => b i.succ) ⟨uv 1, hv⟩).1 (by
            convert hrec using 1
            funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        have hy_eq : πM ⟨uv 0, hu⟩ + πM ⟨uv 1, hv⟩ = πM y :=
          (haddM ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 hadd
        rw [hu_eq, hv_eq, hy_eq]
      · intro hval
        rcases hsurjM (πM (a 0) * πM (b 0)) with ⟨u, hu⟩
        rcases hsurjM (∑ i : Fin k, πM (a i.succ) * πM (b i.succ)) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, (hmulM (a 0) (b 0) u).1 hu.symm, ?_,
          (haddM u v y).1 (by rw [hu, hv, hval])⟩
        convert (hM_k (fun i => a i.succ) (fun i => b i.succ) v).2 hv.symm using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
    · intro a b y
      dsimp only [φ]
      rw [realize_fExTuples, Fin.sum_univ_succ]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul, realize_relAdd]
      constructor
      · rintro ⟨uv, hu, hv, hmul, hrec, hadd⟩
        have hu_eq : πG (a 0) * πG (b 0) = πG ⟨uv 0, hu⟩ := (hmulG (a 0) (b 0) ⟨uv 0, hu⟩).2 hmul
        have hv_eq : (∑ i : Fin k, πG (a i.succ) * πG (b i.succ)) = πG ⟨uv 1, hv⟩ :=
          (hG_k (fun i => a i.succ) (fun i => b i.succ) ⟨uv 1, hv⟩).1 (by
            convert hrec using 1
            funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        have hy_eq : πG ⟨uv 0, hu⟩ + πG ⟨uv 1, hv⟩ = πG y :=
          (haddG ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 hadd
        rw [hu_eq, hv_eq, hy_eq]
      · intro hval
        rcases hsurjG (πG (a 0) * πG (b 0)) with ⟨u, hu⟩
        rcases hsurjG (∑ i : Fin k, πG (a i.succ) * πG (b i.succ)) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, (hmulG (a 0) (b 0) u).1 hu.symm, ?_,
          (haddG u v y).1 (by rw [hu, hv, hval])⟩
        convert (hG_k (fun i => a i.succ) (fun i => b i.succ) v).2 hv.symm using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl

/-- Simultaneous integer constant compiler `π y = (c : K)` in BOTH `M` and `G`. -/
private lemma exists_natConst_formula {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (paramsM : Fin p → M) (paramsG : Fin p → G)
    {KM : Type} [Field KM] (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)} → KM)
    (hsurjM : Function.Surjective πM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG] (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1)))) :
    ∀ k : ℕ, ∃ φ : groupLanguage.Formula (Fin p ⊕ Fin d),
      (∀ y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)},
        φ.Realize (Sum.elim paramsM y.1) ↔ πM y = (k : KM)) ∧
      (∀ y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)},
        φ.Realize (Sum.elim paramsG y.1) ↔ πG y = (k : KG)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fIsZero I Sum.inl Sum.inr, ?_, ?_⟩
    · intro y; rw [realize_fIsZero]; simp only [Nat.cast_zero]
      constructor
      · rintro ⟨_, h0⟩; rcases hsurjM 0 with ⟨z0, hz0⟩
        have ha := (haddM y z0 z0).2 (h0 z0.1 z0.2); rw [hz0, add_zero] at ha; exact ha
      · intro hy; exact ⟨y.2, fun x hx => (haddM y ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hy, zero_add])⟩
    · intro y; rw [realize_fIsZero]; simp only [Nat.cast_zero]
      constructor
      · rintro ⟨_, h0⟩; rcases hsurjG 0 with ⟨z0, hz0⟩
        have ha := (haddG y z0 z0).2 (h0 z0.1 z0.2); rw [hz0, add_zero] at ha; exact ha
      · intro hy; exact ⟨y.2, fun x hx => (haddG y ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hy, zero_add])⟩
  | succ k ih =>
    rcases ih with ⟨φ_k, hM_k, hG_k⟩
    let α := Fin p ⊕ Fin d
    let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
    let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr j)
    let uvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (0, j)
    let vvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (1, j)
    let φ : groupLanguage.Formula α :=
      fExTuples 2 d
        (fListAnd
          [relDom I pr uvar, relDom I pr vvar,
           Formula.relabel (Sum.elim pr uvar) φ_k,
           fIsOne I pr vvar,
           relAdd I pr uvar vvar yvar])
    refine ⟨φ, ?_, ?_⟩
    · intro y; dsimp only [φ]; rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_fIsOne, realize_relAdd,
        Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨uv, hu, hv, hk, ⟨_, h1⟩, hadd⟩
        have hu_eq : πM ⟨uv 0, hu⟩ = (k : KM) :=
          (hM_k ⟨uv 0, hu⟩).1 (by convert hk using 1; funext z; cases z <;> rfl)
        have hv_eq : πM ⟨uv 1, hv⟩ = 1 := by
          rcases hsurjM 1 with ⟨z1, hz1⟩
          have hm := (hmulM ⟨uv 1, hv⟩ z1 z1).2 (h1 z1.1 z1.2); rw [hz1, mul_one] at hm; exact hm
        have hy_eq := (haddM ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 hadd
        rw [← hy_eq, hu_eq, hv_eq]
      · intro hy
        rcases hsurjM (k : KM) with ⟨u, hu⟩
        rcases hsurjM (1 : KM) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ⟨v.2, fun x hx => (hmulM v ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hv, one_mul])⟩,
          (haddM u v y).1 (by rw [hu, hv, hy])⟩
        convert (hM_k u).2 hu using 1; funext z; cases z <;> rfl
    · intro y; dsimp only [φ]; rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_fIsOne, realize_relAdd,
        Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨uv, hu, hv, hk, ⟨_, h1⟩, hadd⟩
        have hu_eq : πG ⟨uv 0, hu⟩ = (k : KG) :=
          (hG_k ⟨uv 0, hu⟩).1 (by convert hk using 1; funext z; cases z <;> rfl)
        have hv_eq : πG ⟨uv 1, hv⟩ = 1 := by
          rcases hsurjG 1 with ⟨z1, hz1⟩
          have hm := (hmulG ⟨uv 1, hv⟩ z1 z1).2 (h1 z1.1 z1.2); rw [hz1, mul_one] at hm; exact hm
        have hy_eq := (haddG ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 hadd
        rw [← hy_eq, hu_eq, hv_eq]
      · intro hy
        rcases hsurjG (k : KG) with ⟨u, hu⟩
        rcases hsurjG (1 : KG) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ⟨v.2, fun x hx => (hmulG v ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hv, one_mul])⟩,
          (haddG u v y).1 (by rw [hu, hv, hy])⟩
        convert (hG_k u).2 hu using 1; funext z; cases z <;> rfl

private lemma exists_intConst_formula {p d : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (paramsM : Fin p → M) (paramsG : Fin p → G)
    {KM : Type} [Field KM] (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)} → KM)
    (hsurjM : Function.Surjective πM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG] (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (c : ℤ) :
    ∃ φ : groupLanguage.Formula (Fin p ⊕ Fin d),
      (∀ y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)},
        φ.Realize (Sum.elim paramsM y.1) ↔ πM y = (c : KM)) ∧
      (∀ y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)},
        φ.Realize (Sum.elim paramsG y.1) ↔ πG y = (c : KG)) := by
  cases c with
  | ofNat k =>
    simpa using exists_natConst_formula I paramsM paramsG πM hsurjM haddM hmulM πG hsurjG haddG hmulG k
  | negSucc k =>
    rcases exists_natConst_formula I paramsM paramsG πM hsurjM haddM hmulM πG hsurjG haddG hmulG (k + 1) with
      ⟨φ_pos, hM_pos, hG_pos⟩
    let α := Fin p ⊕ Fin d
    let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
    let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inl (Sum.inr j)
    let uvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (0, j)
    let zvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun j => Sum.inr (1, j)
    let φ : groupLanguage.Formula α :=
      fExTuples 2 d
        (fListAnd
          [relDom I pr uvar, relDom I pr zvar,
           Formula.relabel (Sum.elim pr uvar) φ_pos,
           fIsZero I pr zvar,
           relAdd I pr yvar uvar zvar])
    refine ⟨φ, ?_, ?_⟩
    · intro y; dsimp only [φ]; rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_fIsZero, realize_relAdd,
        Int.cast_negSucc]
      constructor
      · rintro ⟨uv, hu, hz, hpos, ⟨_, hz0⟩, hadd⟩
        have hu_eq : πM ⟨uv 0, hu⟩ = ((k + 1 : ℕ) : KM) :=
          (hM_pos ⟨uv 0, hu⟩).1 (by convert hpos using 1; funext z; cases z <;> rfl)
        have hz_eq : πM ⟨uv 1, hz⟩ = 0 := by
          rcases hsurjM 0 with ⟨w0, hw0⟩
          have ha := (haddM ⟨uv 1, hz⟩ w0 w0).2 (hz0 w0.1 w0.2); rw [hw0, add_zero] at ha; exact ha
        have ha := (haddM y ⟨uv 0, hu⟩ ⟨uv 1, hz⟩).2 hadd
        rw [hu_eq, hz_eq] at ha
        push_cast at ha ⊢
        exact eq_neg_of_add_eq_zero_left ha
      · intro hy
        rcases hsurjM ((k + 1 : ℕ) : KM) with ⟨u, hu⟩
        rcases hsurjM (0 : KM) with ⟨z0, hz0⟩
        refine ⟨![u.1, z0.1], u.2, z0.2, ?_,
          ⟨z0.2, fun x hx => (haddM z0 ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hz0, zero_add])⟩,
          (haddM y u z0).1 (by rw [hy, hu, hz0]; push_cast; ring)⟩
        convert (hM_pos u).2 hu using 1; funext z; cases z <;> rfl
    · intro y; dsimp only [φ]; rw [realize_fExTuples]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_fIsZero, realize_relAdd,
        Int.cast_negSucc]
      constructor
      · rintro ⟨uv, hu, hz, hpos, ⟨_, hz0⟩, hadd⟩
        have hu_eq : πG ⟨uv 0, hu⟩ = ((k + 1 : ℕ) : KG) :=
          (hG_pos ⟨uv 0, hu⟩).1 (by convert hpos using 1; funext z; cases z <;> rfl)
        have hz_eq : πG ⟨uv 1, hz⟩ = 0 := by
          rcases hsurjG 0 with ⟨w0, hw0⟩
          have ha := (haddG ⟨uv 1, hz⟩ w0 w0).2 (hz0 w0.1 w0.2); rw [hw0, add_zero] at ha; exact ha
        have ha := (haddG y ⟨uv 0, hu⟩ ⟨uv 1, hz⟩).2 hadd
        rw [hu_eq, hz_eq] at ha
        push_cast at ha ⊢
        exact eq_neg_of_add_eq_zero_left ha
      · intro hy
        rcases hsurjG ((k + 1 : ℕ) : KG) with ⟨u, hu⟩
        rcases hsurjG (0 : KG) with ⟨z0, hz0⟩
        refine ⟨![u.1, z0.1], u.2, z0.2, ?_,
          ⟨z0.2, fun x hx => (haddG z0 ⟨x, hx⟩ ⟨x, hx⟩).1 (by rw [hz0, zero_add])⟩,
          (haddG y u z0).1 (by rw [hy, hu, hz0]; push_cast; ring)⟩
        convert (hG_pos u).2 hu using 1; funext z; cases z <;> rfl

/-- Simultaneous recursive `MvPolynomial (Fin n × Fin n) ℤ` evaluation compiler in BOTH `M` and `G`. -/
private lemma exists_mvPoly_formula {p d n : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (paramsM : Fin p → M) (paramsG : Fin p → G)
    {KM : Type} [Field KM] (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)} → KM)
    (hsurjM : Function.Surjective πM)
    (_heqM : ∀ x y, πM x = πM y ↔ I.φ_eq.Realize (Sum.elim paramsM (Sum.elim x.1 y.1)))
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim paramsM (Sum.elim x.1 (Sum.elim y.1 z.1))))
    {KG : Type u} [Field KG] (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)} → KG)
    (hsurjG : Function.Surjective πG)
    (_heqG : ∀ x y, πG x = πG y ↔ I.φ_eq.Realize (Sum.elim paramsG (Sum.elim x.1 y.1)))
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim paramsG (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (q : MvPolynomial (Fin n × Fin n) ℤ) :
    ∃ φ : groupLanguage.Formula (Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d)),
      (∀ (A : (Fin n × Fin n) → {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)})
         (y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim paramsM x)}),
        φ.Realize (Sum.elim paramsM (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1)) ↔
          MvPolynomial.aeval (fun ij => πM (A ij)) q = πM y) ∧
      (∀ (A : (Fin n × Fin n) → {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)})
         (y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim paramsG x)}),
        φ.Realize (Sum.elim paramsG (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1)) ↔
          MvPolynomial.aeval (fun ij => πG (A ij)) q = πG y) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rcases exists_intConst_formula I paramsM paramsG πM hsurjM haddM hmulM πG hsurjG haddG hmulG c with
      ⟨φ_c, hM_c, hG_c⟩
    let relMap : (Fin p ⊕ Fin d) → (Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d))
      | Sum.inl i => Sum.inl i
      | Sum.inr j => Sum.inr (Sum.inr j)
    refine ⟨Formula.relabel relMap φ_c, ?_, ?_⟩
    · intro A y
      rw [Formula.realize_relabel, MvPolynomial.aeval_C]
      have h := hM_c y
      have hcast : (algebraMap ℤ KM c) = (c : KM) := rfl
      rw [hcast, eq_comm]
      have hfun : Sum.elim paramsM (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1) ∘ relMap =
          Sum.elim paramsM y.1 := by funext z; cases z <;> rfl
      rw [hfun]; exact h
    · intro A y
      rw [Formula.realize_relabel, MvPolynomial.aeval_C]
      have h := hG_c y
      have hcast : (algebraMap ℤ KG c) = (c : KG) := rfl
      rw [hcast, eq_comm]
      have hfun : Sum.elim paramsG (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1) ∘ relMap =
          Sum.elim paramsG y.1 := by funext z; cases z <;> rfl
      rw [hfun]; exact h
  | add q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨φ₁, hM₁, hG₁⟩
    rcases ih₂ with ⟨φ₂, hM₂, hG₂⟩
    let α := Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d)
    let pr : Fin p → (α ⊕ (Fin 2 × Fin d)) := fun i => Sum.inl (Sum.inl i)
    let Avar : (Fin n × Fin n) → Fin d → (α ⊕ (Fin 2 × Fin d)) := fun ij k => Sum.inl (Sum.inr (Sum.inl (ij, k)))
    let yvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun k => Sum.inl (Sum.inr (Sum.inr k))
    let uvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun k => Sum.inr (0, k)
    let vvar : Fin d → (α ⊕ (Fin 2 × Fin d)) := fun k => Sum.inr (1, k)
    let map1 : α → (α ⊕ (Fin 2 × Fin d))
      | Sum.inl i => pr i
      | Sum.inr (Sum.inl (ij, k)) => Avar ij k
      | Sum.inr (Sum.inr k) => uvar k
    let map2 : α → (α ⊕ (Fin 2 × Fin d))
      | Sum.inl i => pr i
      | Sum.inr (Sum.inl (ij, k)) => Avar ij k
      | Sum.inr (Sum.inr k) => vvar k
    let φ : groupLanguage.Formula α :=
      fExTuples 2 d
        (fListAnd
          [relDom I pr uvar, relDom I pr vvar,
           Formula.relabel map1 φ₁, Formula.relabel map2 φ₂,
           relAdd I pr uvar vvar yvar])
    refine ⟨φ, ?_, ?_⟩
    · intro A y; dsimp only [φ]; rw [realize_fExTuples, map_add]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relAdd]
      constructor
      · rintro ⟨uv, hu, hv, h1, h2, ha⟩
        have hu_eq := (hM₁ A ⟨uv 0, hu⟩).1 (by convert h1 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        have hv_eq := (hM₂ A ⟨uv 1, hv⟩).1 (by convert h2 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        rw [hu_eq, hv_eq]
        exact (haddM ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 ha
      · intro hval
        rcases hsurjM (MvPolynomial.aeval (fun ij => πM (A ij)) q₁) with ⟨u, hu⟩
        rcases hsurjM (MvPolynomial.aeval (fun ij => πM (A ij)) q₂) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ?_, (haddM u v y).1 (by rw [hu, hv, hval])⟩
        · convert (hM₁ A u).2 hu.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
        · convert (hM₂ A v).2 hv.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
    · intro A y; dsimp only [φ]; rw [realize_fExTuples, map_add]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relAdd]
      constructor
      · rintro ⟨uv, hu, hv, h1, h2, ha⟩
        have hu_eq := (hG₁ A ⟨uv 0, hu⟩).1 (by convert h1 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        have hv_eq := (hG₂ A ⟨uv 1, hv⟩).1 (by convert h2 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        rw [hu_eq, hv_eq]
        exact (haddG ⟨uv 0, hu⟩ ⟨uv 1, hv⟩ y).2 ha
      · intro hval
        rcases hsurjG (MvPolynomial.aeval (fun ij => πG (A ij)) q₁) with ⟨u, hu⟩
        rcases hsurjG (MvPolynomial.aeval (fun ij => πG (A ij)) q₂) with ⟨v, hv⟩
        refine ⟨![u.1, v.1], u.2, v.2, ?_, ?_, (haddG u v y).1 (by rw [hu, hv, hval])⟩
        · convert (hG₁ A u).2 hu.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
        · convert (hG₂ A v).2 hv.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
  | mul_X q₁ ij ih₁ =>
    rcases ih₁ with ⟨φ₁, hM₁, hG₁⟩
    let α := Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d)
    let pr : Fin p → (α ⊕ Fin d) := fun i => Sum.inl (Sum.inl i)
    let Avar : (Fin n × Fin n) → Fin d → (α ⊕ Fin d) := fun ij' k => Sum.inl (Sum.inr (Sum.inl (ij', k)))
    let yvar : Fin d → (α ⊕ Fin d) := fun k => Sum.inl (Sum.inr (Sum.inr k))
    let uvar : Fin d → (α ⊕ Fin d) := fun k => Sum.inr k
    let map1 : α → (α ⊕ Fin d)
      | Sum.inl i => pr i
      | Sum.inr (Sum.inl (ij', k)) => Avar ij' k
      | Sum.inr (Sum.inr k) => uvar k
    let φ : groupLanguage.Formula α :=
      fExFin (k := d)
        (fListAnd
          [relDom I pr uvar,
           Formula.relabel map1 φ₁,
           relMul I pr uvar (Avar ij) yvar])
    refine ⟨φ, ?_, ?_⟩
    · intro A y; dsimp only [φ]; rw [realize_fExFin, map_mul, MvPolynomial.aeval_X]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul]
      constructor
      · rintro ⟨u, hu, h1, hm⟩
        have hu_eq := (hM₁ A ⟨u, hu⟩).1 (by convert h1 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        rw [hu_eq]
        exact (hmulM ⟨u, hu⟩ (A ij) y).2 hm
      · intro hval
        rcases hsurjM (MvPolynomial.aeval (fun ij' => πM (A ij')) q₁) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, (hmulM u (A ij) y).1 (by rw [hu, hval])⟩
        convert (hM₁ A u).2 hu.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
    · intro A y; dsimp only [φ]; rw [realize_fExFin, map_mul, MvPolynomial.aeval_X]
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, Formula.realize_relabel, realize_relMul]
      constructor
      · rintro ⟨u, hu, h1, hm⟩
        have hu_eq := (hG₁ A ⟨u, hu⟩).1 (by convert h1 using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        rw [hu_eq]
        exact (hmulG ⟨u, hu⟩ (A ij) y).2 hm
      · intro hval
        rcases hsurjG (MvPolynomial.aeval (fun ij' => πG (A ij')) q₁) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, (hmulG u (A ij) y).1 (by rw [hu, hval])⟩
        convert (hG₁ A u).2 hu.symm using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl

private def relEnt {p d n : ℕ}
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    {α : Type} (i j : Fin n) (pr : Fin p → α) (g : α) (x : Fin d → α) :
    groupLanguage.Formula α :=
  Formula.relabel (Sum.elim pr (Sum.elim (fun _ => g) x)) (φ_entry i j)

private lemma realize_relEnt {p d n : ℕ}
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    {α : Type} {H : Type*} [groupLanguage.Structure H] (i j : Fin n) (pr : Fin p → α)
    (g : α) (x : Fin d → α) (v : α → H) :
    (relEnt φ_entry i j pr g x).Realize v ↔
      (φ_entry i j).Realize (Sum.elim (v ∘ pr) (Sum.elim (fun _ => v g) (v ∘ x))) := by
  unfold relEnt
  rw [Formula.realize_relabel]
  exact Iff.of_eq (congrArg (φ_entry i j).Realize (by funext z; rcases z with _ | (_ | _) <;> rfl))

private lemma transfer_matrix_entries {p d n : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (params : Fin p → M)
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    {KM : Type} [Field KM]
    (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} → KM)
    (ρM : M →* Matrix.GeneralLinearGroup (Fin n) KM)
    (hsurjM : Function.Surjective πM)
    (heqM : ∀ x y, πM x = πM y ↔ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1)))
    (hentryM : ∀ g i j x, (ρM g).val i j = πM x ↔
      (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1)))
    {KG : Type u} [Field KG]
    (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} → KG)
    (heqG : ∀ x y, πG x = πG y ↔ I.φ_eq.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 y.1))) :
    ∃ matG : G → Matrix (Fin n) (Fin n) KG,
      ∀ (g : G) (i j : Fin n)
        (x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
        matG g i j = πG x ↔
          (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1)) := by
  classical
  -- Step 2: Transfer totality & functionality of φ_entry i j to build matG : G → Matrix (Fin n) (Fin n) KG
  have hentry_tot : ∀ (i j : Fin n) (g : G),
      ∃ x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)},
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1)) := by
    intro i j
    let ψ : groupLanguage.Formula (Fin p) :=
      fAll1 (fExFin (k := d)
        (relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
          relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) Sum.inr))
    have hM_sat : ψ.Realize params := by
      rw [realize_fAll1]; intro g; rw [realize_fExFin]
      rcases hsurjM ((ρM g).val i j) with ⟨x, hx⟩
      refine ⟨x.1, ?_⟩
      rw [realize_inf', realize_relDom, realize_relEnt]
      exact ⟨x.2, (hentryM g i j x).1 hx.symm⟩
    have hG_sat := (f.map_formula ψ params).2 hM_sat
    intro g
    have hg := (realize_fExFin _ _).1 ((realize_fAll1 _ _).1 hG_sat g)
    rcases hg with ⟨x, hx⟩
    rw [realize_inf', realize_relDom, realize_relEnt] at hx
    exact ⟨⟨x, hx.1⟩, hx.2⟩
  have hentry_func : ∀ (i j : Fin n) (g : G)
      (x₁ x₂ : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x₁.1)) →
      (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x₂.1)) →
      πG x₁ = πG x₂ := by
    intro i j
    let ψ : groupLanguage.Formula (Fin p) :=
      fAll1 (fAllTuples 2 d
        ((fListAnd
          [relDom I (Sum.inl ∘ Sum.inl) (tv 0), relDom I (Sum.inl ∘ Sum.inl) (tv 1),
           relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) (tv 0),
           relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) (tv 1)]) ⟹
          relEq I (Sum.inl ∘ Sum.inl) (tv 0) (tv 1)))
    have hM_sat : ψ.Realize params := by
      rw [realize_fAll1]; intro g; rw [realize_fAllTuples]; intro xs
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEnt,
        realize_relEq]
      rintro ⟨h0, h1, he0, he1⟩
      have e0 := (hentryM g i j ⟨xs 0, h0⟩).2 he0
      have e1 := (hentryM g i j ⟨xs 1, h1⟩).2 he1
      exact (heqM ⟨xs 0, h0⟩ ⟨xs 1, h1⟩).1 (e0.symm.trans e1)
    have hG_sat := (f.map_formula ψ params).2 hM_sat
    intro g x₁ x₂ h1 h2
    have hg := (realize_fAllTuples 2 d _ _).1 ((realize_fAll1 _ _).1 hG_sat g) ![x₁.1, x₂.1]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEnt,
      realize_relEq] at hg
    exact (heqG x₁ x₂).2 (hg ⟨x₁.2, x₂.2, h1, h2⟩)
  have hentry_congr : ∀ (i j : Fin n) (g : G)
      (x₁ x₂ : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      πG x₁ = πG x₂ →
      (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x₁.1)) →
      (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x₂.1)) := by
    intro i j
    let ψ : groupLanguage.Formula (Fin p) :=
      fAll1 (fAllTuples 2 d
        ((fListAnd
          [relDom I (Sum.inl ∘ Sum.inl) (tv 0), relDom I (Sum.inl ∘ Sum.inl) (tv 1),
           relEq I (Sum.inl ∘ Sum.inl) (tv 0) (tv 1),
           relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) (tv 0)]) ⟹
          relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) (tv 1)))
    have hM_sat : ψ.Realize params := by
      rw [realize_fAll1]; intro g; rw [realize_fAllTuples]; intro xs
      simp only [realize_imp', realize_fListAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEnt,
        realize_relEq]
      rintro ⟨h0, h1, heq, he0⟩
      have e0 := (hentryM g i j ⟨xs 0, h0⟩).2 he0
      have eq01 := (heqM ⟨xs 0, h0⟩ ⟨xs 1, h1⟩).2 heq
      exact (hentryM g i j ⟨xs 1, h1⟩).1 (e0.trans eq01)
    have hG_sat := (f.map_formula ψ params).2 hM_sat
    intro g x₁ x₂ heq h1
    have hg := (realize_fAllTuples 2 d _ _).1 ((realize_fAll1 _ _).1 hG_sat g) ![x₁.1, x₂.1]
    simp only [realize_imp', realize_fListAnd, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_relDom, realize_relEnt,
      realize_relEq] at hg
    exact hg ⟨x₁.2, x₂.2, (heqG x₁ x₂).1 heq, h1⟩
  let matG (g : G) : Matrix (Fin n) (Fin n) KG :=
    fun i j => πG (Classical.choose (hentry_tot i j g))
  have hmatG_iff : ∀ (g : G) (i j : Fin n)
      (x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      matG g i j = πG x ↔
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1)) := by
    intro g i j x
    dsimp only [matG]
    constructor
    · intro h
      exact hentry_congr i j g _ x h (Classical.choose_spec (hentry_tot i j g))
    · intro h
      exact hentry_func i j g _ x (Classical.choose_spec (hentry_tot i j g)) h
  exact ⟨matG, hmatG_iff⟩

private lemma transfer_matrix_hom {p d n : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (params : Fin p → M)
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    {KM : Type} [Field KM]
    (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} → KM)
    (ρM : M →* Matrix.GeneralLinearGroup (Fin n) KM)
    (hsurjM : Function.Surjective πM)
    (hinjM : Function.Injective ρM)
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hentryM : ∀ g i j x, (ρM g).val i j = πM x ↔
      (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1)))
    {KG : Type u} [Field KG]
    (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} → KG)
    (hsurjG : Function.Surjective πG)
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (matG : G → Matrix (Fin n) (Fin n) KG)
    (hmatG_iff : ∀ (g : G) (i j : Fin n)
      (x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      matG g i j = πG x ↔
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1))) :
    ∃ ρG : G →* Matrix.GeneralLinearGroup (Fin n) KG,
      Function.Injective ρG ∧ ∀ g, (ρG g).val = matG g := by
  classical
  have hentry_tot : ∀ (i j : Fin n) (g : G),
      ∃ x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)},
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1)) := by
    intro i j g
    rcases hsurjG (matG g i j) with ⟨x, hx⟩
    exact ⟨x, (hmatG_iff g i j x).1 hx.symm⟩
  -- Step 3: Transfer matG 1 = 1, matG (g * h) = matG g * matG h, and injectivity
  have hmatG_one : matG 1 = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      let ψ : groupLanguage.Formula (Fin p) :=
        fAll1 (fAllFin (k := d)
          ((fId (Sum.inl (Sum.inr ())) ⊓
            relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
            relEnt φ_entry i i (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) Sum.inr) ⟹
            fIsOne I (Sum.inl ∘ Sum.inl) Sum.inr))
      have hM_sat : ψ.Realize params := by
        rw [realize_fAll1]; intro e; rw [realize_fAllFin]; intro x
        simp only [realize_imp', realize_inf',
          realize_fId, realize_relDom, realize_relEnt, realize_fIsOne]
        rintro ⟨⟨he1, hx⟩, hent⟩
        subst he1
        have hval : πM ⟨x, hx⟩ = 1 := by
          have := (hentryM 1 i i ⟨x, hx⟩).2 hent
          simpa using this.symm
        exact ⟨hx, fun w hw => (hmulM ⟨x, hx⟩ ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hval, one_mul])⟩
      have hG_sat := (f.map_formula ψ params).2 hM_sat
      let x0 := Classical.choose (hentry_tot i i 1)
      have hx0 := Classical.choose_spec (hentry_tot i i 1)
      have h1 := (realize_fAllFin _ _).1 ((realize_fAll1 _ _).1 hG_sat 1) x0.1
      simp only [realize_imp', realize_inf',
        realize_fId, realize_relDom, realize_relEnt, realize_fIsOne] at h1
      have h1' := (h1 ⟨⟨rfl, x0.2⟩, hx0⟩).2
      rcases hsurjG 1 with ⟨u, hu⟩
      have hm := (hmulG x0 u u).2 (h1' u.1 u.2)
      rw [hu, mul_one] at hm
      have hmx : matG 1 i i = πG x0 := (hmatG_iff 1 i i x0).2 hx0
      simpa [Matrix.one_apply, hmx] using hm
    · let ψ : groupLanguage.Formula (Fin p) :=
        fAll1 (fAllFin (k := d)
          ((fId (Sum.inl (Sum.inr ())) ⊓
            relDom I (Sum.inl ∘ Sum.inl) Sum.inr ⊓
            relEnt φ_entry i j (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) Sum.inr) ⟹
            fIsZero I (Sum.inl ∘ Sum.inl) Sum.inr))
      have hM_sat : ψ.Realize params := by
        rw [realize_fAll1]; intro e; rw [realize_fAllFin]; intro x
        simp only [realize_imp', realize_inf',
          realize_fId, realize_relDom, realize_relEnt, realize_fIsZero]
        rintro ⟨⟨he1, hx⟩, hent⟩
        subst he1
        have hval : πM ⟨x, hx⟩ = 0 := by
          have := (hentryM 1 i j ⟨x, hx⟩).2 hent
          simpa [Matrix.one_apply, hij] using this.symm
        exact ⟨hx, fun w hw => (haddM ⟨x, hx⟩ ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hval, zero_add])⟩
      have hG_sat := (f.map_formula ψ params).2 hM_sat
      let x0 := Classical.choose (hentry_tot i j 1)
      have hx0 := Classical.choose_spec (hentry_tot i j 1)
      have h0 := (realize_fAllFin _ _).1 ((realize_fAll1 _ _).1 hG_sat 1) x0.1
      simp only [realize_imp', realize_inf',
        realize_fId, realize_relDom, realize_relEnt, realize_fIsZero] at h0
      have h0' := (h0 ⟨⟨rfl, x0.2⟩, hx0⟩).2
      rcases hsurjG 0 with ⟨z0, hz0⟩
      have ha := (haddG x0 z0 z0).2 (h0' z0.1 z0.2)
      rw [hz0, add_zero] at ha
      have hmx : matG 1 i j = πG x0 := (hmatG_iff 1 i j x0).2 hx0
      simpa [Matrix.one_apply, hij, hmx] using ha
  rcases exists_finDot_formula I params (f ∘ params) πM hsurjM haddM hmulM πG hsurjG haddG hmulG n with
    ⟨φ_dot, hM_dot, hG_dot⟩
  have hmatG_mul : ∀ g h : G, matG (g * h) = matG g * matG h := by
    intro g h
    ext i j
    rw [Matrix.mul_apply]
    -- Sentence: ∀ g h gh, g * h = gh → ∀ a b : Fin n → Dom, ∀ y ∈ Dom,
    -- (∀ k, ent(i, k, g, a k) ∧ ent(k, j, h, b k)) ∧ ent(i, j, gh, y) → dot(a, b, y)
    let β0 := ((Fin n × Fin d) ⊕ ((Fin n × Fin d) ⊕ Fin d))
    let β := Fin 3 ⊕ β0
    let eβ0 : β0 ≃ Fin (n * d + (n * d + d)) :=
      Equiv.sumCongr finProdFinEquiv (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)) |>.trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv) |>.trans finSumFinEquiv
    let eβ : β ≃ Fin (3 + (n * d + (n * d + d))) :=
      Equiv.sumCongr (Equiv.refl _) eβ0 |>.trans finSumFinEquiv
    let pr : Fin p → (Fin p ⊕ β) := Sum.inl
    let g0 : Fin p ⊕ β := Sum.inr (Sum.inl 0)
    let g1 : Fin p ⊕ β := Sum.inr (Sum.inl 1)
    let g2 : Fin p ⊕ β := Sum.inr (Sum.inl 2)
    let avar (k : Fin n) : Fin d → (Fin p ⊕ β) := fun r => Sum.inr (Sum.inr (Sum.inl (k, r)))
    let bvar (k : Fin n) : Fin d → (Fin p ⊕ β) := fun r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, r))))
    let yvar : Fin d → (Fin p ⊕ β) := fun r => Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))
    let dotMap : (Fin p ⊕ β0) → (Fin p ⊕ β)
      | Sum.inl r => Sum.inl r
      | Sum.inr z => Sum.inr (Sum.inr z)
    let prems : List (groupLanguage.Formula (Fin p ⊕ β)) :=
      fProd g0 g1 g2 :: relDom I pr yvar :: relEnt φ_entry i j pr g2 yvar ::
        ((List.finRange n).flatMap fun k =>
          [relDom I pr (avar k), relDom I pr (bvar k),
           relEnt φ_entry i k pr g0 (avar k), relEnt φ_entry k j pr g1 (bvar k)])
    let ψ : groupLanguage.Formula (Fin p) :=
      fAllFintype eβ (fListAnd prems ⟹ Formula.relabel dotMap φ_dot)
    have hM_sat : ψ.Realize params := by
      rw [realize_fAllFintype]; intro gx
      simp only [realize_imp', realize_fListAnd,
        Formula.realize_relabel]
      intro hprems
      let gs : Fin 3 → M := fun r => gx (Sum.inl r)
      let x : β0 → M := fun z => gx (Sum.inr z)
      have hpr : gs 0 * gs 1 = gs 2 := by
        have := hprems (fProd g0 g1 g2) (List.mem_cons_self ..)
        rwa [realize_fProd] at this
      have hy_dom : I.φ_dom.Realize (Sum.elim params (fun r => x (Sum.inr (Sum.inr r)))) := by
        have := hprems (relDom I pr yvar) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rwa [realize_relDom] at this
      have hy_ent : (φ_entry i j).Realize
          (Sum.elim params (Sum.elim (fun _ => gs 2) (fun r => x (Sum.inr (Sum.inr r))))) := by
        have := hprems (relEnt φ_entry i j pr g2 yvar)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        rwa [realize_relEnt] at this
      have hflat : ∀ (k : Fin n) (φ' : groupLanguage.Formula (Fin p ⊕ β)),
          φ' ∈ [relDom I pr (avar k), relDom I pr (bvar k),
                relEnt φ_entry i k pr g0 (avar k), relEnt φ_entry k j pr g1 (bvar k)] →
          φ' ∈ prems := fun k φ' hφ' =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.2 ⟨k, List.mem_finRange k, hφ'⟩)))
      have ha_dom : ∀ k : Fin n, I.φ_dom.Realize (Sum.elim params (fun r => x (Sum.inl (k, r)))) := by
        intro k
        have := hprems _ (hflat k _ (List.mem_cons_self ..)); rwa [realize_relDom] at this
      have hb_dom : ∀ k : Fin n, I.φ_dom.Realize (Sum.elim params (fun r => x (Sum.inr (Sum.inl (k, r))))) := by
        intro k
        have := hprems _ (hflat k _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        rwa [realize_relDom] at this
      let aD : Fin n → {z : Fin d → M // I.φ_dom.Realize (Sum.elim params z)} :=
        fun k => ⟨fun r => x (Sum.inl (k, r)), ha_dom k⟩
      let bD : Fin n → {z : Fin d → M // I.φ_dom.Realize (Sum.elim params z)} :=
        fun k => ⟨fun r => x (Sum.inr (Sum.inl (k, r))), hb_dom k⟩
      let yD : {z : Fin d → M // I.φ_dom.Realize (Sum.elim params z)} :=
        ⟨fun r => x (Sum.inr (Sum.inr r)), hy_dom⟩
      have ha_eq : ∀ k : Fin n, (ρM (gs 0)).val i k = πM (aD k) := by
        intro k
        have := hprems _ (hflat k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        rw [realize_relEnt] at this
        exact (hentryM (gs 0) i k (aD k)).2 this
      have hb_eq : ∀ k : Fin n, (ρM (gs 1)).val k j = πM (bD k) := by
        intro k
        have := hprems _ (hflat k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        rw [realize_relEnt] at this
        exact (hentryM (gs 1) k j (bD k)).2 this
      have hy_eq : (ρM (gs 2)).val i j = πM yD := (hentryM (gs 2) i j yD).2 hy_ent
      have hdot : (∑ k : Fin n, πM (aD k) * πM (bD k)) = πM yD := by
        have hm : ((ρM (gs 0) * ρM (gs 1)).val : Matrix (Fin n) (Fin n) KM) i j =
            ((ρM (gs 2)).val : Matrix (Fin n) (Fin n) KM) i j := by
          rw [← map_mul, hpr]
        change (∑ k : Fin n, (ρM (gs 0)).val i k * (ρM (gs 1)).val k j) = (ρM (gs 2)).val i j at hm
        rw [← hy_eq, ← hm]
        apply Finset.sum_congr rfl; intro k _; rw [ha_eq k, hb_eq k]
      have hfun : (Sum.elim params gx ∘ dotMap) =
          Sum.elim params (Sum.elim (Function.uncurry fun k => (aD k).1)
            (Sum.elim (Function.uncurry fun k => (bD k).1) yD.1)) := by
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
      rw [hfun]
      exact (hM_dot aD bD yD).2 hdot
    have hG_sat := (f.map_formula ψ params).2 hM_sat
    let aD (k : Fin n) := Classical.choose (hentry_tot i k g)
    let bD (k : Fin n) := Classical.choose (hentry_tot k j h)
    let yD := Classical.choose (hentry_tot i j (g * h))
    let xG : β0 → G := Sum.elim (Function.uncurry fun k => (aD k).1)
      (Sum.elim (Function.uncurry fun k => (bD k).1) yD.1)
    rw [realize_fAllFintype] at hG_sat
    have hres := hG_sat (Sum.elim ![g, h, g * h] xG)
    simp only [realize_imp', realize_fListAnd,
      Formula.realize_relabel] at hres
    have hdotG := hres (by
      intro φ' hφ'
      simp only [prems, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
        List.not_mem_nil, or_false] at hφ'
      rcases hφ' with rfl | rfl | rfl | ⟨k, hcase⟩
      · rw [realize_fProd]; rfl
      · rw [realize_relDom]; exact yD.2
      · rw [realize_relEnt]; exact Classical.choose_spec (hentry_tot i j (g * h))
      · rcases hcase with rfl | rfl | rfl | rfl
        · rw [realize_relDom]; exact (aD k).2
        · rw [realize_relDom]; exact (bD k).2
        · rw [realize_relEnt]; exact Classical.choose_spec (hentry_tot i k g)
        · rw [realize_relEnt]; exact Classical.choose_spec (hentry_tot k j h))
    have heq := (hG_dot aD bD yD).1 (by
      have hfun : (Sum.elim (f ∘ params) (Sum.elim ![g, h, g * h] xG) ∘ dotMap) =
          Sum.elim (f ∘ params) (Sum.elim (Function.uncurry fun k => (aD k).1)
            (Sum.elim (Function.uncurry fun k => (bD k).1) yD.1)) := by
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
      rwa [← hfun])
    have hyG : matG (g * h) i j = πG yD :=
      (hmatG_iff (g * h) i j yD).2 (Classical.choose_spec (hentry_tot i j (g * h)))
    have haG : ∀ k, matG g i k = πG (aD k) :=
      fun k => (hmatG_iff g i k (aD k)).2 (Classical.choose_spec (hentry_tot i k g))
    have hbG : ∀ k, matG h k j = πG (bD k) :=
      fun k => (hmatG_iff h k j (bD k)).2 (Classical.choose_spec (hentry_tot k j h))
    rw [hyG, ← heq]
    apply Finset.sum_congr rfl; intro k _; rw [haG k, hbG k]
  have hmatG_inj : Function.Injective matG := by
    let β0 := (Fin n × Fin n) × Fin d
    let β := Fin 2 ⊕ β0
    let eβ0 : β0 ≃ Fin ((n * n) * d) :=
      Equiv.prodCongr finProdFinEquiv (Equiv.refl _) |>.trans finProdFinEquiv
    let eβ : β ≃ Fin (2 + (n * n) * d) :=
      Equiv.sumCongr (Equiv.refl _) eβ0 |>.trans finSumFinEquiv
    let pr : Fin p → (Fin p ⊕ β) := Sum.inl
    let g0 : Fin p ⊕ β := Sum.inr (Sum.inl 0)
    let g1 : Fin p ⊕ β := Sum.inr (Sum.inl 1)
    let Avar (i j : Fin n) : Fin d → (Fin p ⊕ β) := fun r => Sum.inr (Sum.inr ((i, j), r))
    let prems : List (groupLanguage.Formula (Fin p ⊕ β)) :=
      (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
        [relDom I pr (Avar i j), relEnt φ_entry i j pr g0 (Avar i j), relEnt φ_entry i j pr g1 (Avar i j)]
    let ψ : groupLanguage.Formula (Fin p) :=
      fAllFintype eβ (fListAnd prems ⟹ fEq g0 g1)
    have hM_sat : ψ.Realize params := by
      rw [realize_fAllFintype]; intro gx
      simp only [realize_imp', realize_fListAnd, realize_fEq]
      intro hprems
      let gs : Fin 2 → M := fun r => gx (Sum.inl r)
      let x : β0 → M := fun z => gx (Sum.inr z)
      apply hinjM
      apply Units.ext
      ext i j
      have hdom : I.φ_dom.Realize (Sum.elim params (fun r => x ((i, j), r))) := by
        have hmem : relDom I pr (Avar i j) ∈ prems := by
          simp [prems, List.mem_flatMap]; exact ⟨i, j, Or.inl rfl⟩
        have := hprems _ hmem; rwa [realize_relDom] at this
      have he0 : (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => gs 0) (fun r => x ((i, j), r)))) := by
        have hmem : relEnt φ_entry i j pr g0 (Avar i j) ∈ prems := by
          simp [prems, List.mem_flatMap]; exact ⟨i, j, Or.inr (Or.inl rfl)⟩
        have := hprems _ hmem; rwa [realize_relEnt] at this
      have he1 : (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => gs 1) (fun r => x ((i, j), r)))) := by
        have hmem : relEnt φ_entry i j pr g1 (Avar i j) ∈ prems := by
          simp [prems, List.mem_flatMap]; exact ⟨i, j, Or.inr (Or.inr rfl)⟩
        have := hprems _ hmem; rwa [realize_relEnt] at this
      exact ((hentryM (gs 0) i j ⟨_, hdom⟩).2 he0).trans ((hentryM (gs 1) i j ⟨_, hdom⟩).2 he1).symm
    have hG_sat := (f.map_formula ψ params).2 hM_sat
    intro g h hgh
    let xG : β0 → G := fun ⟨⟨i, j⟩, r⟩ => (Classical.choose (hentry_tot i j g)).1 r
    rw [realize_fAllFintype] at hG_sat
    have hres := hG_sat (Sum.elim ![g, h] xG)
    simp only [realize_imp', realize_fListAnd, realize_fEq] at hres
    exact hres (by
      intro φ' hφ'
      simp only [prems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hφ'
      rcases hφ' with ⟨i, j, rfl | rfl | rfl⟩
      · rw [realize_relDom]; exact (Classical.choose (hentry_tot i j g)).2
      · rw [realize_relEnt]; exact Classical.choose_spec (hentry_tot i j g)
      · rw [realize_relEnt]
        have heq_ij : matG h i j = πG (Classical.choose (hentry_tot i j g)) := by
          rw [← hgh]
          exact (hmatG_iff g i j _).2 (Classical.choose_spec (hentry_tot i j g))
        exact (hmatG_iff h i j _).1 heq_ij)
  let ρG : G →* Matrix.GeneralLinearGroup (Fin n) KG :=
    { toFun := fun g =>
        ⟨matG g, matG g⁻¹,
          by rw [← hmatG_mul, mul_inv_cancel, hmatG_one],
          by rw [← hmatG_mul, inv_mul_cancel, hmatG_one]⟩
      map_one' := Units.ext hmatG_one
      map_mul' := fun g h => Units.ext (hmatG_mul g h) }
  have hρG_inj : Function.Injective ρG := fun g h hgh =>
    hmatG_inj (congrArg Units.val hgh)
  exact ⟨ρG, hρG_inj, fun _ => rfl⟩

private lemma transfer_zariski_closed {p d n : ℕ} (I : FieldInterpData p d)
    {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G) (params : Fin p → M)
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    {KM : Type} [Field KM]
    (πM : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)} → KM)
    (ρM : M →* Matrix.GeneralLinearGroup (Fin n) KM)
    (E : Finset (MvPolynomial (Fin n × Fin n) ℤ))
    (hsurjM : Function.Surjective πM)
    (heqM : ∀ x y, πM x = πM y ↔ I.φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1)))
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      I.φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      I.φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hentryM : ∀ g i j x, (ρM g).val i j = πM x ↔
      (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1)))
    (hE_M : ∀ A : Matrix.GeneralLinearGroup (Fin n) KM, A ∈ ρM.range ↔
      ∀ q ∈ E, MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) q = 0)
    {KG : Type u} [Field KG]
    (πG : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} → KG)
    (hsurjG : Function.Surjective πG)
    (heqG : ∀ x y, πG x = πG y ↔ I.φ_eq.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 y.1)))
    (haddG : ∀ x y z, πG x + πG y = πG z ↔
      I.φ_add.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulG : ∀ x y z, πG x * πG y = πG z ↔
      I.φ_mul.Realize (Sum.elim (f ∘ params) (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (ρG : G →* Matrix.GeneralLinearGroup (Fin n) KG)
    (hmatG_iff : ∀ (g : G) (i j : Fin n)
      (x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      (ρG g).val i j = πG x ↔
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1))) :
    ∀ A : Matrix.GeneralLinearGroup (Fin n) KG, A ∈ ρG.range ↔
      ∀ q ∈ ((fun q => MvPolynomial.map (Int.castRingHom KG) q) '' (E : Set (MvPolynomial (Fin n × Fin n) ℤ))),
        MvPolynomial.eval (fun ij => A.val ij.1 ij.2) q = 0 := by
  classical
  rcases exists_finDot_formula I params (f ∘ params) πM hsurjM haddM hmulM πG hsurjG haddG hmulG n with
    ⟨φ_dot, hM_dot, hG_dot⟩
  -- Step 4: Transfer Zariski-closedness for E : Finset (MvPolynomial (Fin n × Fin n) ℤ)
  have hE_list : ∀ q ∈ E, ∃ φ : groupLanguage.Formula (Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d)),
      (∀ (A : (Fin n × Fin n) → {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)})
         (y : {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)}),
        φ.Realize (Sum.elim params (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1)) ↔
          MvPolynomial.aeval (fun ij => πM (A ij)) q = πM y) ∧
      (∀ (A : (Fin n × Fin n) → {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)})
         (y : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
        φ.Realize (Sum.elim (f ∘ params) (Sum.elim (Function.uncurry fun ij => (A ij).1) y.1)) ↔
          MvPolynomial.aeval (fun ij => πG (A ij)) q = πG y) :=
    fun q _ => exists_mvPoly_formula I params (f ∘ params) πM hsurjM heqM haddM hmulM
      πG hsurjG heqG haddG hmulG q
  let polyZeroForm (q : MvPolynomial (Fin n × Fin n) ℤ)
      (φq : groupLanguage.Formula (Fin p ⊕ (((Fin n × Fin n) × Fin d) ⊕ Fin d))) :
      groupLanguage.Formula (Fin p ⊕ ((Fin n × Fin n) × Fin d)) :=
    fExFin (k := d)
      (fListAnd
        [relDom I (Sum.inl ∘ Sum.inl) Sum.inr,
         fIsZero I (Sum.inl ∘ Sum.inl) Sum.inr,
         Formula.relabel
           (fun z => match z with
             | Sum.inl r => Sum.inl (Sum.inl r)
             | Sum.inr (Sum.inl ijk) => Sum.inl (Sum.inr ijk)
             | Sum.inr (Sum.inr k) => Sum.inr k) φq])
  -- Build single formula expressing ∀ A B : Mat, (A*B = 1 ∧ B*A = 1) → ((∃ g, mat g = A) ↔ ∀ q ∈ E, q(A) = 0)
  let MatIdx := (Fin n × Fin n) × Fin d
  let eMat : MatIdx ≃ Fin ((n * n) * d) :=
    Equiv.prodCongr finProdFinEquiv (Equiv.refl _) |>.trans finProdFinEquiv
  let eMat2 : (MatIdx ⊕ MatIdx) ≃ Fin ((n * n) * d + (n * n) * d) :=
    Equiv.sumCongr eMat eMat |>.trans finSumFinEquiv
  let α2 := Fin p ⊕ (MatIdx ⊕ MatIdx)
  let pr2 : Fin p → α2 := Sum.inl
  let Avar2 (i j : Fin n) : Fin d → α2 := fun r => Sum.inr (Sum.inl ((i, j), r))
  let Bvar2 (i j : Fin n) : Fin d → α2 := fun r => Sum.inr (Sum.inr ((i, j), r))
  -- Formula for (A * B)_{i, j} = δ_{i, j}
  let dotEqDelta (Afn Bfn : Fin n → Fin n → Fin d → α2) (i j : Fin n) : groupLanguage.Formula α2 :=
    fExFin (k := d)
      (fListAnd
        [relDom I (Sum.inl ∘ pr2) Sum.inr,
         (if i = j then fIsOne I (Sum.inl ∘ pr2) Sum.inr else fIsZero I (Sum.inl ∘ pr2) Sum.inr),
         Formula.relabel
           (fun z => match z with
             | Sum.inl r => Sum.inl (pr2 r)
             | Sum.inr (Sum.inl (k, r)) => Sum.inl (Afn i k r)
             | Sum.inr (Sum.inr (Sum.inl (k, r))) => Sum.inl (Bfn k j r)
             | Sum.inr (Sum.inr (Sum.inr r)) => Sum.inr r) φ_dot])
  let invPrems : List (groupLanguage.Formula α2) :=
    ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
      [relDom I pr2 (Avar2 i j), relDom I pr2 (Bvar2 i j),
       dotEqDelta Avar2 Bvar2 i j, dotEqDelta Bvar2 Avar2 i j])
  let inRangeForm : groupLanguage.Formula α2 :=
    fEx1 (fListAnd ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
      [relEnt φ_entry i j (Sum.inl ∘ pr2) (Sum.inr ()) (Sum.inl ∘ Avar2 i j)]))
  let E_forms : List (groupLanguage.Formula α2) :=
    E.toList.map fun q =>
      if hq : q ∈ E then
        Formula.relabel
          (fun z => match z with
            | Sum.inl r => Sum.inl r
            | Sum.inr ijk => Sum.inr (Sum.inl ijk))
          (polyZeroForm q (Classical.choose (hE_list q hq)))
      else fTrue
  let ψ_zar : groupLanguage.Formula (Fin p) :=
    fAllFintype eMat2 (fListAnd invPrems ⟹ (inRangeForm ⇔ fListAnd E_forms))
  -- Helper lemma for dotEqDelta realization in any interpreted field
  have hdotEqDelta_M : ∀ (A B : (Fin n × Fin n) → {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)})
      (i j : Fin n),
      (dotEqDelta Avar2 Bvar2 i j).Realize
        (Sum.elim params (Sum.elim (Function.uncurry fun ij => (A ij).1) (Function.uncurry fun ij => (B ij).1))) ↔
        (∑ k : Fin n, πM (A (i, k)) * πM (B (k, j))) = (if i = j then (1 : KM) else 0) := by
    intro A B i j
    dsimp only [dotEqDelta]
    rw [realize_fExFin]
    simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, realize_relDom, Formula.realize_relabel]
    split_ifs with hij
    · constructor
      · rintro ⟨y, hy, h1, hdot⟩
        rw [realize_fIsOne] at h1
        have hy1 : πM ⟨y, hy⟩ = 1 := by
          rcases hsurjM 1 with ⟨u, hu⟩
          have hm := (hmulM ⟨y, hy⟩ u u).2 (h1.2 u.1 u.2); rw [hu, mul_one] at hm; exact hm
        have hd := (hM_dot (fun k => A (i, k)) (fun k => B (k, j)) ⟨y, hy⟩).1 (by
          convert hdot using 1; funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        rw [hd, hy1]
      · intro hsum
        rcases hsurjM (1 : KM) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, ?_⟩
        · rw [realize_fIsOne]
          exact ⟨u.2, fun w hw => (hmulM u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, one_mul])⟩
        · convert (hM_dot (fun k => A (i, k)) (fun k => B (k, j)) u).2 (hsum.trans hu.symm) using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
    · constructor
      · rintro ⟨y, hy, h0, hdot⟩
        rw [realize_fIsZero] at h0
        have hy0 : πM ⟨y, hy⟩ = 0 := by
          rcases hsurjM 0 with ⟨u, hu⟩
          have ha := (haddM ⟨y, hy⟩ u u).2 (h0.2 u.1 u.2); rw [hu, add_zero] at ha; exact ha
        have hd := (hM_dot (fun k => A (i, k)) (fun k => B (k, j)) ⟨y, hy⟩).1 (by
          convert hdot using 1; funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        rw [hd, hy0]
      · intro hsum
        rcases hsurjM (0 : KM) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, ?_⟩
        · rw [realize_fIsZero]
          exact ⟨u.2, fun w hw => (haddM u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, zero_add])⟩
        · convert (hM_dot (fun k => A (i, k)) (fun k => B (k, j)) u).2 (hsum.trans hu.symm) using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
  have hdotEqDelta_M_swap : ∀ (A B : (Fin n × Fin n) → {x : Fin d → M // I.φ_dom.Realize (Sum.elim params x)})
      (i j : Fin n),
      (dotEqDelta Bvar2 Avar2 i j).Realize
        (Sum.elim params (Sum.elim (Function.uncurry fun ij => (A ij).1) (Function.uncurry fun ij => (B ij).1))) ↔
        (∑ k : Fin n, πM (B (i, k)) * πM (A (k, j))) = (if i = j then (1 : KM) else 0) := by
    intro A B i j
    dsimp only [dotEqDelta]
    rw [realize_fExFin]
    simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, realize_relDom, Formula.realize_relabel]
    split_ifs with hij
    · constructor
      · rintro ⟨y, hy, h1, hdot⟩
        rw [realize_fIsOne] at h1
        have hy1 : πM ⟨y, hy⟩ = 1 := by
          rcases hsurjM 1 with ⟨u, hu⟩
          have hm := (hmulM ⟨y, hy⟩ u u).2 (h1.2 u.1 u.2); rw [hu, mul_one] at hm; exact hm
        have hd := (hM_dot (fun k => B (i, k)) (fun k => A (k, j)) ⟨y, hy⟩).1 (by
          convert hdot using 1; funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        rw [hd, hy1]
      · intro hsum
        rcases hsurjM (1 : KM) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, ?_⟩
        · rw [realize_fIsOne]
          exact ⟨u.2, fun w hw => (hmulM u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, one_mul])⟩
        · convert (hM_dot (fun k => B (i, k)) (fun k => A (k, j)) u).2 (hsum.trans hu.symm) using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
    · constructor
      · rintro ⟨y, hy, h0, hdot⟩
        rw [realize_fIsZero] at h0
        have hy0 : πM ⟨y, hy⟩ = 0 := by
          rcases hsurjM 0 with ⟨u, hu⟩
          have ha := (haddM ⟨y, hy⟩ u u).2 (h0.2 u.1 u.2); rw [hu, add_zero] at ha; exact ha
        have hd := (hM_dot (fun k => B (i, k)) (fun k => A (k, j)) ⟨y, hy⟩).1 (by
          convert hdot using 1; funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
        rw [hd, hy0]
      · intro hsum
        rcases hsurjM (0 : KM) with ⟨u, hu⟩
        refine ⟨u.1, u.2, ?_, ?_⟩
        · rw [realize_fIsZero]
          exact ⟨u.2, fun w hw => (haddM u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, zero_add])⟩
        · convert (hM_dot (fun k => B (i, k)) (fun k => A (k, j)) u).2 (hsum.trans hu.symm) using 1
          funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
  have hM_zar : ψ_zar.Realize params := by
    rw [realize_fAllFintype]; intro x
    simp only [realize_imp', realize_iff',
      realize_fListAnd]
    intro hinv
    have hA_dom : ∀ i j : Fin n, I.φ_dom.Realize (Sum.elim params (fun r => x (Sum.inl ((i, j), r)))) := by
      intro i j
      have hmem : relDom I pr2 (Avar2 i j) ∈ invPrems := by
        simp [invPrems, List.mem_flatMap]; exact ⟨i, j, Or.inl rfl⟩
      have := hinv _ hmem; rwa [realize_relDom] at this
    have hB_dom : ∀ i j : Fin n, I.φ_dom.Realize (Sum.elim params (fun r => x (Sum.inr ((i, j), r)))) := by
      intro i j
      have hmem : relDom I pr2 (Bvar2 i j) ∈ invPrems := by
        simp [invPrems, List.mem_flatMap]; exact ⟨i, j, Or.inr (Or.inl rfl)⟩
      have := hinv _ hmem; rwa [realize_relDom] at this
    let AD : (Fin n × Fin n) → {z : Fin d → M // I.φ_dom.Realize (Sum.elim params z)} :=
      fun ij => ⟨fun r => x (Sum.inl (ij, r)), hA_dom ij.1 ij.2⟩
    let BD : (Fin n × Fin n) → {z : Fin d → M // I.φ_dom.Realize (Sum.elim params z)} :=
      fun ij => ⟨fun r => x (Sum.inr (ij, r)), hB_dom ij.1 ij.2⟩
    let AM : Matrix (Fin n) (Fin n) KM := fun i j => πM (AD (i, j))
    let BM : Matrix (Fin n) (Fin n) KM := fun i j => πM (BD (i, j))
    have hAB : AM * BM = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hmem : dotEqDelta Avar2 Bvar2 i j ∈ invPrems := by
        simp [invPrems, List.mem_flatMap]; exact ⟨i, j, Or.inr (Or.inr (Or.inl rfl))⟩
      have h := hinv _ hmem
      exact (hdotEqDelta_M AD BD i j).1 (by convert h using 1; funext z; rcases z with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl)
    have hBA : BM * AM = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hmem : dotEqDelta Bvar2 Avar2 i j ∈ invPrems := by
        simp [invPrems, List.mem_flatMap]; exact ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
      have h := hinv _ hmem
      exact (hdotEqDelta_M_swap AD BD i j).1 (by convert h using 1; funext z; rcases z with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl)
    let U : Matrix.GeneralLinearGroup (Fin n) KM := ⟨AM, BM, hAB, hBA⟩
    have hrange_iff : inRangeForm.Realize (Sum.elim params x) ↔ U ∈ ρM.range := by
      dsimp only [inRangeForm]
      rw [realize_fEx1]
      constructor
      · rintro ⟨g, hg⟩
        rw [realize_fListAnd] at hg
        refine ⟨g, Units.ext ?_⟩
        ext i j
        have hmem : relEnt φ_entry i j (Sum.inl ∘ pr2) (Sum.inr ()) (Sum.inl ∘ Avar2 i j) ∈
            ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
              [relEnt φ_entry i j (Sum.inl ∘ pr2) (Sum.inr ()) (Sum.inl ∘ Avar2 i j)]) := by
          simp [List.mem_flatMap]; exact ⟨i, j, rfl⟩
        have := hg _ hmem
        rw [realize_relEnt] at this
        exact (hentryM g i j (AD (i, j))).2 this
      · rintro ⟨g, hg⟩
        refine ⟨g, ?_⟩
        rw [realize_fListAnd]
        intro φ' hφ'
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hφ'
        rcases hφ' with ⟨i, j, rfl⟩
        rw [realize_relEnt]
        have hij : (ρM g).val i j = πM (AD (i, j)) := by rw [hg]
        exact (hentryM g i j (AD (i, j))).1 hij
    have hE_iff : (∀ φ' ∈ E_forms, φ'.Realize (Sum.elim params x)) ↔
        ∀ q ∈ E, MvPolynomial.aeval (fun ij : Fin n × Fin n => U.val ij.1 ij.2) q = 0 := by
      constructor
      · intro h q hq
        have hmem : (if hq' : q ∈ E then
            Formula.relabel
              (fun z => match z with
                | Sum.inl r => Sum.inl r
                | Sum.inr ijk => Sum.inr (Sum.inl ijk))
              (polyZeroForm q (Classical.choose (hE_list q hq')))
          else fTrue) ∈ E_forms := List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩
        have hq_sat := h _ hmem
        rw [dif_pos hq, Formula.realize_relabel] at hq_sat
        dsimp only [polyZeroForm] at hq_sat
        rw [realize_fExFin] at hq_sat
        rcases hq_sat with ⟨y, hy⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel] at hy
        rcases hy with ⟨hy_dom, ⟨_, hy0⟩, hpoly⟩
        have hy_zero : πM ⟨y, hy_dom⟩ = 0 := by
          rcases hsurjM 0 with ⟨z0, hz0⟩
          have ha := (haddM ⟨y, hy_dom⟩ z0 z0).2 (hy0 z0.1 z0.2); rw [hz0, add_zero] at ha; exact ha
        have heval := (Classical.choose_spec (hE_list q hq)).1 AD ⟨y, hy_dom⟩ |>.1 (by
          convert hpoly using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
        exact heval.trans hy_zero
      · intro h φ' hφ'
        rcases List.mem_map.1 hφ' with ⟨q, hq_list, rfl⟩
        have hq : q ∈ E := Finset.mem_toList.1 hq_list
        rw [dif_pos hq, Formula.realize_relabel]
        dsimp only [polyZeroForm]
        rw [realize_fExFin]
        rcases hsurjM 0 with ⟨z0, hz0⟩
        refine ⟨z0.1, ?_⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel]
        refine ⟨z0.2, ⟨z0.2, fun w hw => (haddM z0 ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hz0, zero_add])⟩, ?_⟩
        have heval : MvPolynomial.aeval (fun ij => πM (AD ij)) q = πM z0 := (h q hq).trans hz0.symm
        convert ((Classical.choose_spec (hE_list q hq)).1 AD z0).2 heval using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
    exact hrange_iff.trans ((hE_M U).trans hE_iff.symm)
  have hG_zar := (f.map_formula ψ_zar params).2 hM_zar
  intro A
  have hA_ex : ∀ ij : Fin n × Fin n,
      ∃ x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}, πG x = A.val ij.1 ij.2 :=
    fun ij => hsurjG (A.val ij.1 ij.2)
  have hB_ex : ∀ ij : Fin n × Fin n,
      ∃ x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}, πG x = A.inv ij.1 ij.2 :=
    fun ij => hsurjG (A.inv ij.1 ij.2)
  let AG : (Fin n × Fin n) → {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} :=
    fun ij => Classical.choose (hA_ex ij)
  let BG : (Fin n × Fin n) → {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)} :=
    fun ij => Classical.choose (hB_ex ij)
  have hAG : ∀ ij, πG (AG ij) = A.val ij.1 ij.2 := fun ij => Classical.choose_spec (hA_ex ij)
  have hBG : ∀ ij, πG (BG ij) = A.inv ij.1 ij.2 := fun ij => Classical.choose_spec (hB_ex ij)
  let xG : (MatIdx ⊕ MatIdx) → G :=
    Sum.elim (Function.uncurry fun ij => (AG ij).1) (Function.uncurry fun ij => (BG ij).1)
  have hG_inst := (realize_fAllFintype eMat2 _ _).1 hG_zar xG
  simp only [realize_imp', realize_iff',
    realize_fListAnd] at hG_inst
  have hG_iff := hG_inst (by
    intro φ' hφ'
    simp only [invPrems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hφ'
    rcases hφ' with ⟨i, j, rfl | rfl | rfl | rfl⟩
    · rw [realize_relDom]; exact (AG (i, j)).2
    · rw [realize_relDom]; exact (BG (i, j)).2
    · dsimp only [dotEqDelta]; rw [realize_fExFin]
      have hmul_ij : (∑ k : Fin n, πG (AG (i, k)) * πG (BG (k, j))) = if i = j then (1 : KG) else 0 := by
        have h1 := congrFun (congrFun A.val_inv i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simpa [hAG, hBG] using h1
      split_ifs with hij
      · rcases hsurjG (1 : KG) with ⟨u, hu⟩
        refine ⟨u.1, ?_⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsOne, Formula.realize_relabel]
        refine ⟨u.2, ⟨u.2, fun w hw => (hmulG u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, one_mul])⟩, ?_⟩
        have h1 : (∑ k : Fin n, πG (AG (i, k)) * πG (BG (k, j))) = πG u := by
          rw [hmul_ij, if_pos hij, hu]
        convert (hG_dot (fun k => AG (i, k)) (fun k => BG (k, j)) u).2 h1 using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
      · rcases hsurjG (0 : KG) with ⟨u, hu⟩
        refine ⟨u.1, ?_⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel]
        refine ⟨u.2, ⟨u.2, fun w hw => (haddG u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, zero_add])⟩, ?_⟩
        have h0 : (∑ k : Fin n, πG (AG (i, k)) * πG (BG (k, j))) = πG u := by
          rw [hmul_ij, if_neg hij, hu]
        convert (hG_dot (fun k => AG (i, k)) (fun k => BG (k, j)) u).2 h0 using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
    · dsimp only [dotEqDelta]; rw [realize_fExFin]
      have hmul_ij : (∑ k : Fin n, πG (BG (i, k)) * πG (AG (k, j))) = if i = j then (1 : KG) else 0 := by
        have h1 := congrFun (congrFun A.inv_val i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simpa [hAG, hBG] using h1
      split_ifs with hij
      · rcases hsurjG (1 : KG) with ⟨u, hu⟩
        refine ⟨u.1, ?_⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsOne, Formula.realize_relabel]
        refine ⟨u.2, ⟨u.2, fun w hw => (hmulG u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, one_mul])⟩, ?_⟩
        have h1 : (∑ k : Fin n, πG (BG (i, k)) * πG (AG (k, j))) = πG u := by
          rw [hmul_ij, if_pos hij, hu]
        convert (hG_dot (fun k => BG (i, k)) (fun k => AG (k, j)) u).2 h1 using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl
      · rcases hsurjG (0 : KG) with ⟨u, hu⟩
        refine ⟨u.1, ?_⟩
        simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel]
        refine ⟨u.2, ⟨u.2, fun w hw => (haddG u ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hu, zero_add])⟩, ?_⟩
        have h0 : (∑ k : Fin n, πG (BG (i, k)) * πG (AG (k, j))) = πG u := by
          rw [hmul_ij, if_neg hij, hu]
        convert (hG_dot (fun k => BG (i, k)) (fun k => AG (k, j)) u).2 h0 using 1
        funext z; rcases z with _ | ((⟨_, _⟩) | ((⟨_, _⟩) | _)) <;> rfl)
  have hrangeG : A ∈ ρG.range ↔ inRangeForm.Realize (Sum.elim (f ∘ params) xG) := by
    dsimp only [inRangeForm]; rw [realize_fEx1]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      rw [realize_fListAnd]
      intro φ' hφ'
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hφ'
      rcases hφ' with ⟨i, j, rfl⟩
      rw [realize_relEnt]
      have hij : (ρG g).val i j = πG (AG (i, j)) := by
        rw [hg]
        exact (hAG (i, j)).symm
      exact (hmatG_iff g i j (AG (i, j))).1 hij
    · rintro ⟨g, hg⟩
      rw [realize_fListAnd] at hg
      refine ⟨g, Units.ext ?_⟩
      ext i j
      have hmem : relEnt φ_entry i j (Sum.inl ∘ pr2) (Sum.inr ()) (Sum.inl ∘ Avar2 i j) ∈
          ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
            [relEnt φ_entry i j (Sum.inl ∘ pr2) (Sum.inr ()) (Sum.inl ∘ Avar2 i j)]) := by
        simp [List.mem_flatMap]; exact ⟨i, j, rfl⟩
      have := hg _ hmem
      rw [realize_relEnt] at this
      exact ((hmatG_iff g i j (AG (i, j))).2 this).trans (hAG (i, j))
  have hEG : (∀ φ' ∈ E_forms, φ'.Realize (Sum.elim (f ∘ params) xG)) ↔
      ∀ p_k ∈ (fun q => MvPolynomial.map (Int.castRingHom KG) q) '' (E : Set (MvPolynomial (Fin n × Fin n) ℤ)),
        MvPolynomial.eval (fun ij => A.val ij.1 ij.2) p_k = 0 := by
    constructor
    · rintro h _ ⟨q, hq, rfl⟩
      have hqE : q ∈ E := hq
      have hmem : (if hq' : q ∈ E then
          Formula.relabel
            (fun z => match z with
              | Sum.inl r => Sum.inl r
              | Sum.inr ijk => Sum.inr (Sum.inl ijk))
            (polyZeroForm q (Classical.choose (hE_list q hq')))
        else fTrue) ∈ E_forms := List.mem_map.2 ⟨q, Finset.mem_toList.2 hqE, rfl⟩
      have hq_sat := h _ hmem
      rw [dif_pos hqE, Formula.realize_relabel] at hq_sat
      dsimp only [polyZeroForm] at hq_sat
      rw [realize_fExFin] at hq_sat
      rcases hq_sat with ⟨y, hy⟩
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel] at hy
      rcases hy with ⟨hy_dom, ⟨_, hy0⟩, hpoly⟩
      have hy_zero : πG ⟨y, hy_dom⟩ = 0 := by
        rcases hsurjG 0 with ⟨z0, hz0⟩
        have ha := (haddG ⟨y, hy_dom⟩ z0 z0).2 (hy0 z0.1 z0.2); rw [hz0, add_zero] at ha; exact ha
      have heval := ((Classical.choose_spec (hE_list q hq)).2 AG ⟨y, hy_dom⟩).1 (by
        convert hpoly using 1; funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl)
      have hev_eq : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) (MvPolynomial.map (Int.castRingHom KG) q) =
          MvPolynomial.aeval (fun ij => πG (AG ij)) q := by
        rw [MvPolynomial.eval_map]
        have hfun : (fun ij => A.val ij.1 ij.2) = (fun ij => πG (AG ij)) :=
          funext fun ij => (hAG ij).symm
        rw [hfun]
        rfl
      rw [hev_eq, heval, hy_zero]
    · intro h φ' hφ'
      rcases List.mem_map.1 hφ' with ⟨q, hq_list, rfl⟩
      have hq : q ∈ E := Finset.mem_toList.1 hq_list
      rw [dif_pos hq, Formula.realize_relabel]
      dsimp only [polyZeroForm]
      rw [realize_fExFin]
      rcases hsurjG 0 with ⟨z0, hz0⟩
      refine ⟨z0.1, ?_⟩
      simp only [realize_fListAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_relDom, realize_fIsZero, Formula.realize_relabel]
      refine ⟨z0.2, ⟨z0.2, fun w hw => (haddG z0 ⟨w, hw⟩ ⟨w, hw⟩).1 (by rw [hz0, zero_add])⟩, ?_⟩
      have hev0 := h _ ⟨q, hq, rfl⟩
      have hev_eq : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) (MvPolynomial.map (Int.castRingHom KG) q) =
          MvPolynomial.aeval (fun ij => πG (AG ij)) q := by
        rw [MvPolynomial.eval_map]
        have hfun : (fun ij => A.val ij.1 ij.2) = (fun ij => πG (AG ij)) :=
          funext fun ij => (hAG ij).symm
        rw [hfun]
        rfl
      have heval : MvPolynomial.aeval (fun ij => πG (AG ij)) q = πG z0 := by
        rw [← hev_eq, hev0, hz0]
      convert ((Classical.choose_spec (hE_list q hq)).2 AG z0).2 heval using 1
      funext z; rcases z with _ | ((⟨_, _⟩) | _) <;> rfl
  exact hrangeG.trans (hG_iff.trans hEG)

/-- **Master First-Order Algebraic Group Interpretation Transfer Theorem (`Type 0 → Type u`)**:
    given any elementary embedding `f : M ↪ₑ[groupLanguage] G` and any first-order algebraic-group
    interpretation on `M : Type 0`, unconditionally constructs `IsAlgebraic G` in arbitrary universe `u`. -/
theorem isAlgebraic_of_interpretable {M : Type} {G : Type u} [Group M] [Group G]
    (f : M ↪ₑ[groupLanguage] G)
    (p d n : ℕ) (params : Fin p → M)
    (φ_dom : groupLanguage.Formula (Fin p ⊕ Fin d))
    (φ_eq : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ Fin d)))
    (φ_add : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
    (φ_mul : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
    (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
    (KM : Type) [Field KM] [IsAlgClosed KM]
    (πM : {x : Fin d → M // φ_dom.Realize (Sum.elim params x)} → KM)
    (ρM : M →* Matrix.GeneralLinearGroup (Fin n) KM)
    (E : Finset (MvPolynomial (Fin n × Fin n) ℤ))
    (hsurjM : Function.Surjective πM)
    (hinjM : Function.Injective ρM)
    (heqM : ∀ x y, πM x = πM y ↔ φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1)))
    (haddM : ∀ x y z, πM x + πM y = πM z ↔
      φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hmulM : ∀ x y z, πM x * πM y = πM z ↔
      φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1))))
    (hentryM : ∀ g i j x, (ρM g).val i j = πM x ↔
      (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1)))
    (hE_M : ∀ A : Matrix.GeneralLinearGroup (Fin n) KM, A ∈ ρM.range ↔
      ∀ q ∈ E, MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) q = 0) :
    IsAlgebraic G := by
  let I : FieldInterpData p d := ⟨φ_dom, φ_eq, φ_add, φ_mul⟩
  have hVM : ValidFieldInterp I M params :=
    validFieldInterp_of_field I params πM hsurjM heqM haddM hmulM
  have hVG : ValidFieldInterp I G (f ∘ params) :=
    validFieldInterp_transfer I f params hVM
  rcases exists_quotient_field_of_valid I (f ∘ params) hVG with
    ⟨KG, instFG, πG, hsurjG, heqG, haddG, hmulG⟩
  let : Field KG := instFG
  have hACG : IsAlgClosed KG :=
    isAlgClosed_transfer I f params πM hsurjM haddM hmulM πG hsurjG haddG hmulG
  rcases transfer_matrix_entries I f params φ_entry πM ρM hsurjM heqM hentryM πG heqG with
    ⟨matG, hmatG_iff⟩
  rcases transfer_matrix_hom I f params φ_entry πM ρM hsurjM hinjM haddM hmulM hentryM
      πG hsurjG haddG hmulG matG hmatG_iff with
    ⟨ρG, hρG_inj, hρG_val⟩
  have hρG_iff : ∀ (g : G) (i j : Fin n)
      (x : {x : Fin d → G // I.φ_dom.Realize (Sum.elim (f ∘ params) x)}),
      (ρG g).val i j = πG x ↔
        (φ_entry i j).Realize (Sum.elim (f ∘ params) (Sum.elim (fun _ => g) x.1)) :=
    fun g i j x => by rw [hρG_val g]; exact hmatG_iff g i j x
  have hE_G := transfer_zariski_closed I f params φ_entry πM ρM E hsurjM heqM haddM hmulM
    hentryM hE_M πG hsurjG heqG haddG hmulG ρG hρG_iff
  exact ⟨KG, instFG, hACG, n, ρG, hρG_inj,
    (fun q => MvPolynomial.map (Int.castRingHom KG) q) '' (E : Set (MvPolynomial (Fin n × Fin n) ℤ)),
    hE_G⟩

/-! ## Section 6: Type-0 Borovik–Nesin / Altınel–Borovik–Cherlin Trichotomy & Main Assembly -/

/-- `H1` (Even Type — Settled by Altınel–Borovik–Cherlin 2008, *Simple Groups of Finite Morley Rank*,
    AMS Surveys 145): every countable infinite simple `ω`-stable group `M : Type 0`
    containing an infinite elementary abelian 2-subgroup admits a first-order algebraic-group
    interpretation over an algebraically closed field (characteristic 2 Chevalley group). -/
def H1 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M],
    OmegaStable M →
    (∃ A : Subgroup M, Infinite A ∧ ∀ x ∈ A, x * x = 1) →
    ∃ (p d n : ℕ) (params : Fin p → M)
      (φ_dom : groupLanguage.Formula (Fin p ⊕ Fin d))
      (φ_eq : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ Fin d)))
      (φ_add : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
      (φ_mul : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
      (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
      (K : Type) (_ : Field K) (_ : IsAlgClosed K)
      (π : {x : Fin d → M // φ_dom.Realize (Sum.elim params x)} → K)
      (ρ : M →* Matrix.GeneralLinearGroup (Fin n) K)
      (E : Finset (MvPolynomial (Fin n × Fin n) ℤ)),
      Function.Surjective π ∧
      Function.Injective ρ ∧
      (∀ x y, π x = π y ↔ φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1))) ∧
      (∀ x y z, π x + π y = π z ↔
        φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ x y z, π x * π y = π z ↔
        φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ g i j x, (ρ g).val i j = π x ↔
        (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1))) ∧
      (∀ A : Matrix.GeneralLinearGroup (Fin n) K, A ∈ ρ.range ↔
        ∀ q ∈ E, MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) q = 0)

/-- `H2` (Odd / Mixed Type — Open `char ≠ 2` Frontier): every countable infinite simple
    `ω`-stable group `M : Type 0` having an involution and only finite elementary abelian
    2-subgroups admits a first-order algebraic-group interpretation over an algebraically closed field. -/
def H2 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M],
    OmegaStable M →
    (∃ x : M, x ≠ 1 ∧ x * x = 1) →
    (∀ A : Subgroup M, (∀ x ∈ A, x * x = 1) → Finite A) →
    ∃ (p d n : ℕ) (params : Fin p → M)
      (φ_dom : groupLanguage.Formula (Fin p ⊕ Fin d))
      (φ_eq : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ Fin d)))
      (φ_add : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
      (φ_mul : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
      (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
      (K : Type) (_ : Field K) (_ : IsAlgClosed K)
      (π : {x : Fin d → M // φ_dom.Realize (Sum.elim params x)} → K)
      (ρ : M →* Matrix.GeneralLinearGroup (Fin n) K)
      (E : Finset (MvPolynomial (Fin n × Fin n) ℤ)),
      Function.Surjective π ∧
      Function.Injective ρ ∧
      (∀ x y, π x = π y ↔ φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1))) ∧
      (∀ x y z, π x + π y = π z ↔
        φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ x y z, π x * π y = π z ↔
        φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ g i j x, (ρ g).val i j = π x ↔
        (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1))) ∧
      (∀ A : Matrix.GeneralLinearGroup (Fin n) K, A ∈ ρ.range ↔
        ∀ q ∈ E, MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) q = 0)

/-- `H3` (Degenerate / No-Involution Type — Open Feit–Thompson Odd-Order Conjecture for Groups
    of Finite Morley Rank): no countable infinite simple `ω`-stable group `M : Type 0`
    is involution-free. -/
def H3 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M],
    OmegaStable M →
    (∀ x : M, x * x = 1 → x = 1) →
    False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_cherlin_zilber_conjecture.main := by
  intro h1 h2 h3 G _ _ _ hΩ
  rcases exists_countable_simple_elementary_subgroup hΩ with
    ⟨M, instM, hInfM, hCntM, hSimpM, f, hΩM⟩
  let : Group M := instM
  have : Infinite M := hInfM
  have : Countable M := hCntM
  have : IsSimpleGroup M := hSimpM
  by_cases hinv : ∃ x : M, x ≠ 1 ∧ x * x = 1
  · by_cases heven : ∃ A : Subgroup M, Infinite A ∧ ∀ x ∈ A, x * x = 1
    · rcases h1 M hΩM heven with
        ⟨p, d, n, params, φ_dom, φ_eq, φ_add, φ_mul, φ_entry, K, instK, hACK, π, ρ, E,
          hsurj, hinj, heq, hadd, hmul, hentry, hE⟩
      let : Field K := instK
      have : IsAlgClosed K := hACK
      exact isAlgebraic_of_interpretable f p d n params φ_dom φ_eq φ_add φ_mul φ_entry
        K π ρ E hsurj hinj heq hadd hmul hentry hE
    · have hfin : ∀ A : Subgroup M, (∀ x ∈ A, x * x = 1) → Finite A := by
        intro A hA
        by_contra hnf
        exact heven ⟨A, not_finite_iff_infinite.1 hnf, hA⟩
      rcases h2 M hΩM hinv hfin with
        ⟨p, d, n, params, φ_dom, φ_eq, φ_add, φ_mul, φ_entry, K, instK, hACK, π, ρ, E,
          hsurj, hinj, heq, hadd, hmul, hentry, hE⟩
      let : Field K := instK
      have : IsAlgClosed K := hACK
      exact isAlgebraic_of_interpretable f p d n params φ_dom φ_eq φ_add φ_mul φ_entry
        K π ρ E hsurj hinj heq hadd hmul hentry hE
  · have hnoinv : ∀ x : M, x * x = 1 → x = 1 := by
      intro x hx
      by_contra hne
      exact hinv ⟨x, hne, hx⟩
    exact (h3 M hΩM hnoinv).elim

end OMA.R_wp_cherlin_zilber_conjecture_R1
