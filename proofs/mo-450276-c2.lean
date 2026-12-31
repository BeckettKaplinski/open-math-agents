import OMAStatements.S_mo_450276_c2

/-!
Each real indexes a unary predicate. The base model contains infinitely many
copies of each finite subset of the reals, recording the predicates true of
a point. In its complete theory every finite pattern has infinitely many
realizations. We prove the requisite back-and-forth property directly.
-/

open OMA.S_mo_450276_c2 FirstOrder FirstOrder.Language CategoryTheory Filter

namespace UnaryExample
noncomputable section
open Classical

inductive Symbol : ℕ → Type
  | test (i : ℝ) : Symbol 1

def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Symbol⟩

def test (i : ℝ) : L.Relations 1 := Symbol.test i

abbrev interpret {M : Type} (p : M → Set ℝ) : L.Structure M where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} r => match r with
    | Symbol.test i => fun v => i ∈ p (v 0)

def profile {M : Type} [L.Structure M] (x : M) : Set ℝ :=
  {i | Structure.RelMap (test i) (fun _ => x)}

abbrev Base := Finset ℝ × ℕ

instance baseStructure : L.Structure Base := interpret fun x => ↑x.1

def T : L.Theory := L.completeTheory Base

def base : Models T := Theory.ModelType.of (L.completeTheory Base) Base

def Rich (M : Type) [L.Structure M] : Prop :=
  ∀ (s : Finset ℝ) (p : Set ℝ) {α : Type} [Finite α] (a : α → M),
    ∃ x : M, (∀ j, x ≠ a j) ∧ ∀ i ∈ s, i ∈ profile x ↔ i ∈ p

theorem baseRich : Rich Base := by
  intro s p α hα a
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => (a j).2).exists_notMem
  refine ⟨(s.filter (· ∈ p), n), fun j h => hn ⟨j, congrArg Prod.snd h.symm⟩, ?_⟩
  intro i hi
  change i ∈ s.filter (· ∈ p) ↔ i ∈ p
  simp [hi]

/-- A sentence requiring a fresh point for the specified finite pattern. -/
def fresh (s : Finset ℝ) (p : Set ℝ) (α : Type) [Finite α] : L.Sentence :=
  let x : L.Term ((Empty ⊕ α) ⊕ Unit) := var (.inr ())
  Formula.iAlls α (Formula.iExs Unit
    (Formula.iInf (fun j : α => (x.equal (var (.inl (.inr j)))).not) ⊓
      Formula.iInf (fun i : ↥s =>
        ((test i.val).formula₁ x).iff (if i.val ∈ p then ⊤ else ⊥))))

theorem realize_fresh (M : Type) [L.Structure M] (s : Finset ℝ) (p : Set ℝ)
    (α : Type) [Finite α] :
    M ⊨ fresh s p α ↔ ∀ a : α → M, ∃ x : M,
      (∀ j, x ≠ a j) ∧ ∀ i ∈ s, i ∈ profile x ↔ i ∈ p := by
  have h (v : (Empty ⊕ α) ⊕ Unit → M) (i : ℝ) :
      Formula.Realize (if i ∈ p then (⊤ : L.Formula _) else ⊥) v ↔ i ∈ p := by
    by_cases hi : i ∈ p <;> simp [hi]
  have hr (i : ℝ) (x : M) : Structure.RelMap (test i) ![x] ↔ i ∈ profile x := by
    have e : ![x] = (fun _ : Fin 1 => x) := funext (Matrix.cons_val_fin_one x ![])
    rw [e]
    rfl
  simp only [fresh, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Formula.realize_iff, Formula.realize_rel₁, Term.realize, Sum.elim_inl, Sum.elim_inr,
    h, hr, Subtype.forall]
  exact forall_congr' fun a => ⟨fun ⟨v, hv⟩ => ⟨v (), hv⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem modelRich (M : Models T) : Rich M := by
  intro s p α hα
  apply (realize_fresh M s p α).mp
  apply T.realize_sentence_of_mem
  exact (realize_fresh Base s p α).mpr (baseRich s p)

section BackAndForth

variable {M N : Type} [L.Structure M] [L.Structure N] {α : Type} {n : ℕ}

/-- Agreement on equality and the named predicates in a finite fragment. -/
structure Agree (s : Finset ℝ) (a : α → M) (b : α → N) : Prop where
  eqs : ∀ i j, a i = a j ↔ b i = b j
  tests : ∀ j i, i ∈ s → (i ∈ profile (a j) ↔ i ∈ profile (b j))

variable {s t : Finset ℝ} {a : α → M} {b : α → N}

theorem Agree.symm (h : Agree s a b) : Agree s b a :=
  ⟨fun i j => (h.eqs i j).symm, fun j i hi => (h.tests j i hi).symm⟩

theorem Agree.mono (h : Agree s a b) (ht : t ⊆ s) : Agree t a b :=
  ⟨h.eqs, fun j i hi => h.tests j i (ht hi)⟩

theorem Agree.forth [Finite α] (h : Agree s a b) (hn : Rich N) (x : M) :
    ∃ y : N, (∀ j, x = a j ↔ y = b j) ∧
      ∀ i ∈ s, i ∈ profile x ↔ i ∈ profile y := by
  by_cases hx : ∃ j, x = a j
  · obtain ⟨j, rfl⟩ := hx
    exact ⟨b j, h.eqs j, h.tests j⟩
  · push Not at hx
    obtain ⟨y, hy, hp⟩ := hn s (profile x) b
    exact ⟨y, fun j => iff_of_false (hx j) (hy j), fun i hi => (hp i hi).symm⟩

theorem Agree.snoc [Finite α] {u : Fin n → M} {v : Fin n → N}
    (h : Agree s (Sum.elim a u) (Sum.elim b v)) (hn : Rich N) (x : M) :
    ∃ y : N, Agree s (Sum.elim a (Fin.snoc u x)) (Sum.elim b (Fin.snoc v y)) := by
  obtain ⟨y, he, hp⟩ := h.forth hn x
  let a' := Sum.elim a (Fin.snoc u x)
  let b' := Sum.elim b (Fin.snoc v y)
  have cases' (i : α ⊕ Fin (n+1)) :
      (∃ j, a' i = Sum.elim a u j ∧ b' i = Sum.elim b v j) ∨
      (a' i = x ∧ b' i = y) := by
    rcases i with i | i
    · exact .inl ⟨.inl i, rfl, rfl⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · right; simp [a', b']
      · exact .inl ⟨.inr j, by simp [a'], by simp [b']⟩
  refine ⟨y, show Agree s a' b' from ⟨?_, ?_⟩⟩
  · intro i j
    rcases cases' i with ⟨k, hk, hk'⟩ | ⟨hk, hk'⟩ <;>
      rcases cases' j with ⟨l, hl, hl'⟩ | ⟨hl, hl'⟩ <;> rw [hk, hk', hl, hl']
    · exact h.eqs k l
    · simpa only [eq_comm] using he k
    · exact he l
    · exact iff_of_true rfl rfl
  · intro j i hi
    rcases cases' j with ⟨k, hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk, hk']
    · exact h.tests k i hi
    · exact hp i hi

theorem var_only (t : L.Term α) : ∃ i, t = var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact nomatch f

theorem finite_fragment [Finite α] (hm : Rich M) (hn : Rich N)
    (φ : L.BoundedFormula α n) :
    ∃ s : Finset ℝ, ∀ (a : α → M) (b : α → N) (u : Fin n → M) (v : Fin n → N),
      Agree s (Sum.elim a u) (Sum.elim b v) →
        (φ.Realize a u ↔ φ.Realize b v) := by
  induction φ with
  | falsum => exact ⟨∅, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := var_only t₁
    obtain ⟨j, rfl⟩ := var_only t₂
    exact ⟨∅, fun _ _ _ _ h => h.eqs i j⟩
  | rel r ts =>
    change Symbol _ at r
    cases r with
    | test i =>
      obtain ⟨j, hj⟩ := var_only (ts 0)
      have ht : ts = fun _ => var j := funext fun k =>
        (congrArg ts (Subsingleton.elim k 0)).trans hj
      subst ts
      exact ⟨{i}, fun _ _ _ _ h => h.tests j i (Finset.mem_singleton_self i)⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, fun a b u v h => ?_⟩
    exact imp_congr (h₁ a b u v (h.mono Finset.subset_union_left))
      (h₂ a b u v (h.mono Finset.subset_union_right))
  | all _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun a b u v h => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro hall y
      obtain ⟨x, hx⟩ := h.symm.snoc hm y
      exact (hs a b _ _ hx.symm).mp (hall x)
    · intro hall x
      obtain ⟨y, hy⟩ := h.snoc hn x
      exact (hs a b _ _ hy).mpr (hall y)

theorem richModel (hm : Rich M) : M ⊨ T := by
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨s, hs⟩ := finite_fragment baseRich hm φ
  have hb : Base ⊨ φ := hφ
  unfold Sentence.Realize Formula.Realize at hb ⊢
  exact (hs _ _ _ _ ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩).mp hb

def elementary (hm : Rich M) (hn : Rich N) (f : M → N)
    (hf : Function.Injective f) (hp : ∀ x, profile (f x) = profile x) : M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    intro k φ a
    obtain ⟨s, hs⟩ := finite_fragment hm hn φ
    refine (hs a (f ∘ a) default default ?_).symm
    constructor
    · rintro (i|i) (j|j) <;> try exact Fin.elim0 (by assumption)
      exact hf.eq_iff.symm
    · rintro (j|j) i hi
      · change i ∈ profile (a j) ↔ i ∈ profile (f (a j))
        rw [hp]
      · exact j.elim0

theorem map_profile (f : M ↪ₑ[L] N) (x : M) : profile (f x) = profile x :=
  Set.ext fun i => f.map_rel (test i) (fun _ => x)

end BackAndForth

/-! Swapping two complete unary profiles preserves richness. For a finite
fragment we can force a further predicate from A to be false, so that
witnesses to richness can always be chosen outside both profiles. -/

def A : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)

theorem infiniteA : A.Infinite :=
  Set.infinite_range_of_injective Nat.cast_injective

def flip : Set ℝ ≃ Set ℝ := _root_.Equiv.swap A Set.univ

def desc (M : Models T) (x : M) : Set ℝ := profile x

abbrev twistStruct (M : Models T) : L.Structure M :=
  interpret (flip ∘ desc M)

theorem twistRich (M : Models T) : @Rich M (twistStruct M) := by
  intro s p α hα a
  obtain ⟨r, hr, hrs⟩ := infiniteA.exists_notMem_finite s.finite_toSet
  obtain ⟨x, hx, hp⟩ := modelRich M (insert r s) (p \ {r}) a
  have he : r ∉ desc M x := by
    change r ∉ profile x
    rw [hp r (Finset.mem_insert_self _ _)]
    simp
  have hfix : flip (desc M x) = desc M x :=
    _root_.Equiv.swap_apply_of_ne_of_ne
      (fun h => he (h.symm ▸ hr)) (fun h => he (h.symm ▸ Set.mem_univ r))
  refine ⟨x, hx, ?_⟩
  intro i hi
  change i ∈ flip (desc M x) ↔ i ∈ p
  have hir : i ≠ r := by rintro rfl; exact hrs hi
  rw [hfix]
  simpa only [desc, Set.mem_sdiff, Set.mem_singleton_iff, hir, not_false_eq_true, and_true]
    using hp i (Finset.mem_insert_of_mem hi)

def twist (M : Models T) : Models T :=
  @Theory.ModelType.mk L T M (twistStruct M) (@richModel M (twistStruct M) (twistRich M)) M.nonempty'

theorem desc_twist (M : Models T) (x : M) :
    desc (twist M) x = flip (desc M x) := rfl

theorem desc_twice (M : Models T) (x : M) :
    desc (twist (twist M)) x = desc M x := by
  change flip (flip (desc M x)) = desc M x
  simp [flip]

theorem twist_base : twist base = base := by
  have hfix : flip ∘ desc base = (fun x : Base => (↑x.1 : Set ℝ)) := by
    funext x
    change flip (↑x.1) = ↑x.1
    apply _root_.Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact infiniteA (h ▸ x.1.finite_toSet)
    · intro h
      exact Set.infinite_univ (h ▸ x.1.finite_toSet)
  have he : twistStruct base = baseStructure :=
    congrArg (interpret (M := Base)) hfix
  unfold twist base Theory.ModelType.of
  erw [Theory.ModelType.mk.injEq]
  exact ⟨rfl, heq_of_eq he⟩

def arrow (M N : Models T) (f : M → N) (hf : Function.Injective f)
    (hp : ∀ x, desc N (f x) = desc M x) : M ⟶ N :=
  elementary (modelRich M) (modelRich N) f hf hp

def twistMap {M N : Models T} (f : M ↪ₑ[L] N) : twist M ⟶ twist N :=
  arrow (twist M) (twist N) f f.injective fun x =>
    congrArg flip (map_profile f x)

def F : Models T ⥤ Models T where
  obj := twist
  map := fun {M N} f => twistMap (M := M) (N := N) f
  map_id := by intros; rfl
  map_comp := by intros; rfl

def doubleIso (M : Models T) : M ≅ twist (twist M) where
  hom := arrow M (twist (twist M)) id Function.injective_id (desc_twice M)
  inv := arrow (twist (twist M)) M id Function.injective_id fun x => (desc_twice M x).symm
  hom_inv_id := rfl
  inv_hom_id := rfl

def involution : 𝟭 (Models T) ≅ F ⋙ F :=
  NatIso.ofComponents doubleIso (by intros; rfl)

def autoEquiv : Models T ≌ Models T :=
  CategoryTheory.Equivalence.mk F F involution involution.symm

/-! For the base model, profiles in an ultrapower are closed under
intersection with A. In the countably indexed example, A is realized
while the full profile is omitted. The swap reverses this asymmetry. -/

section Powers

variable {I : Type}

def point (U : Ultrafilter I) (a : I → Base) : ultrapower U base :=
  Quotient.mk ((U : Filter I).productSetoid (fun _ => Base)) a

theorem point_surj (U : Ultrafilter I) (x : ultrapower U base) :
    ∃ a : I → Base, point U a = x :=
  @Quotient.exists_rep _ ((U : Filter I).productSetoid (fun _ => Base)) x

theorem mem_point (U : Ultrafilter I) (a : I → Base) (r : ℝ) :
    r ∈ desc (ultrapower U base) (point U a) ↔
      ∀ᶠ i in (U : Filter I), r ∈ (a i).1 :=
  Ultraproduct.realize_formula_cast (M := fun _ => Base) (u := U)
    ((test r).formula (fun _ => var ())) (fun _ => a)

theorem full_implies_A (U : Ultrafilter I)
    (x : ultrapower U base) (hx : desc (ultrapower U base) x = Set.univ) :
    ∃ y, desc (ultrapower U base) y = A := by
  obtain ⟨a, rfl⟩ := point_surj U x
  let b : I → Base := fun i => ((a i).1.filter (· ∈ A), 0)
  refine ⟨point U b, Set.ext fun r => ?_⟩
  rw [mem_point]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists
    exact (Finset.mem_filter.mp hi).2
  · intro hr
    have h : r ∈ desc (ultrapower U base) (point U a) := by rw [hx]; trivial
    exact ((mem_point U a r).mp h).mono fun i hi => Finset.mem_filter.mpr ⟨hi, hr⟩

def U₀ : Ultrafilter ℕ := hyperfilter ℕ

theorem has_A : ∃ x, desc (ultrapower U₀ base) x = A := by
  let a : ℕ → Base := fun n => ((Finset.range n).image (Nat.cast : ℕ → ℝ), 0)
  refine ⟨point U₀ a, Set.ext fun r => ?_⟩
  rw [mem_point]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hn
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ((eventually_gt_atTop k).filter_mono Nat.hyperfilter_le_atTop).mono
      fun n hn => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hn, rfl⟩

theorem omits_full (x : ultrapower U₀ base) :
    desc (ultrapower U₀ base) x ≠ Set.univ := by
  obtain ⟨a, rfl⟩ := point_surj U₀ x
  intro h
  have hc : (⋃ n, (↑(a n).1 : Set ℝ)).Countable :=
    Set.countable_iUnion fun n => (a n).1.finite_toSet.countable
  apply (Set.not_countable_univ (α := ℝ))
  rw [← h]
  apply hc.mono
  intro r hr
  obtain ⟨n, hn⟩ := ((mem_point U₀ a r).mp hr).exists
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

end Powers

theorem noIso (I : Type) (V : Ultrafilter I) :
    ¬ Nonempty (twist (ultrapower U₀ base) ≅ ultrapower V base) := by
  rintro ⟨e⟩
  let f : twist (ultrapower U₀ base) ↪ₑ[L] ultrapower V base := e.hom
  let g : ultrapower V base ↪ₑ[L] twist (ultrapower U₀ base) := e.inv
  obtain ⟨x, hx⟩ := has_A
  have hfull : desc (ultrapower V base) (f x) = Set.univ := by
    refine (map_profile f x).trans ((desc_twist _ x).trans ?_)
    rw [hx]
    exact _root_.Equiv.swap_apply_left _ _
  obtain ⟨y, hy⟩ := full_implies_A V (f x) hfull
  have h : flip (desc (ultrapower U₀ base) (g y)) = A :=
    (map_profile g y).trans hy
  apply omits_full (g y)
  apply flip.injective
  exact h.trans (_root_.Equiv.swap_apply_right A Set.univ).symm

end
end UnaryExample

open UnaryExample

theorem OMA.solution : type_of% @OMA.S_mo_450276_c2.main := by
  exact ⟨L, T, completeTheory.isComplete L Base, autoEquiv, base, U₀, twist_base, noIso⟩
