import OMAStatements.S_wp_categorical

-- Reduction wp-categorical.R1 of Does categoricity of atomic models in every $\aleph_n$ imply categoricity in every cardinal?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_categorical_R1

open FirstOrder Language Cardinal OMA.S_wp_categorical
universe w
variable {L : FirstOrder.Language.{w,w}} {T : L.Theory}
variable {M N : Type w} [L.Structure M] [L.Structure N]

/-
The finite systems below are motivated by O. Lessmann, Categoricity and U-rank in
excellent classes, Theorem 2.22 and Remark 2.23. The four statements below are open
local obligations. We do not assume excellence or any cardinal arithmetic.

E consists of elementary self-embeddings of the countable model. A chart in a
larger model is an elementary embedding of this countable model into it.
For s contained in t, d s t includes the chart on s into the chart on t.
The empty chart is the common base. The image p s i of a in the i-th singleton
marks one generator. Increasing relabelings leave the inclusion maps unchanged.

The proof first establishes an atomic model at the first limit and a proper
self-embedding. It then uses a finite approximation argument to glue boundaries,
builds charts on a maximal independent set and proves that they cover the model.
The universe change only transports the language, the countable data and the
finite-index hypotheses. The reconstruction takes place in the original universe.
-/

/- Find a minimal one-point extension over a countable base. Fresh points have the same finite
data over each intermediate copy. Every proper pair over the base supplies one. -/
def H1 : Prop :=
  ∀ (K : FirstOrder.Language.{0,0}) (U : K.Theory) [K.Structure ℕ],
    K.card ≤ ℵ₀ → U.IsComplete → ℕ ⊨ U → IsAtomicModel K ℕ →
    (∀ n : ℕ, AtomicCategorical U (ℵ_ n)) →
    (∃ (X : Type) (_ : K.Structure X), X ⊨ U ∧ IsAtomicModel K X ∧ #X = ℵ_ Ordinal.omega0) →
    (∃ (u : ℕ ↪ₑ[K] ℕ) (x : ℕ), x ∉ Set.range u) →
    let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f}
    let F := Finset ℕ
    ∃ (e : ℕ → ℕ) (a : ℕ), e ∈ E ∧ a ∉ Set.range e ∧
    (∀ f ∈ E, Set.range e ⊆ Set.range f → a ∈ Set.range f → Function.Surjective f) ∧
    (∀ f ∈ E, ∀ k ∈ E, ∀ y ∈ E, ∀ z ∈ E, y ∘ e = f ∘ k → z ∘ e = f ∘ k →
      y a ∉ Set.range f → z a ∉ Set.range f → ∀ n : ℕ,
      ∃ w ∈ E, w (y a) = z a ∧ ∀ i < n, w (f i) = f i) ∧
    (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : F, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ e = b₀ ∧ c a ∈ V ∧ c a ∉ U)

/- Construct coherent countable models on finite ordered sets of generators. Adding a point
outside a copy containing the base and the old generators must realize the enlarged pattern. -/
def H2 : Prop :=
  ∀ (K : FirstOrder.Language.{0,0}) (U : K.Theory) [K.Structure ℕ],
    K.card ≤ ℵ₀ → U.IsComplete → ℕ ⊨ U → IsAtomicModel K ℕ →
    (∀ n : ℕ, AtomicCategorical U (ℵ_ n)) →
    let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f}
    let F := Finset ℕ
    ∀ (e : ℕ → ℕ) (a : ℕ), (e ∈ E ∧ a ∉ Set.range e ∧
    (∀ f ∈ E, Set.range e ⊆ Set.range f → a ∈ Set.range f → Function.Surjective f) ∧
    (∀ f ∈ E, ∀ k ∈ E, ∀ y ∈ E, ∀ z ∈ E, y ∘ e = f ∘ k → z ∘ e = f ∘ k →
      y a ∉ Set.range f → z a ∉ Set.range f → ∀ n : ℕ,
      ∃ w ∈ E, w (y a) = z a ∧ ∀ i < n, w (f i) = f i) ∧
    (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : F, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ e = b₀ ∧ c a ∈ V ∧ c a ∉ U)) →
    ∃ d : F → F → ℕ → ℕ, d ∅ {0} = e ∧
    (let b := fun s => d ∅ s
    let p := fun s i => d {i} s a
    (∀ s t, s ⊆ t → d s t ∈ E) ∧
    (∀ s, d s s = id) ∧
    (∀ s t u, s ⊆ t → t ⊆ u → d t u ∘ d s t = d s u) ∧
    (∀ (s t : F) (r : ℕ → ℕ), s ⊆ t → StrictMonoOn r t → d (s.image r) (t.image r) = d s t) ∧
    a ∉ Set.range (b {0}) ∧
    (∀ s, Set.InjOn (p s) ↑s) ∧
    (∀ s f, f ∈ E → (∀ t, t ⊂ s → Set.range (d t s) ⊆ Set.range f) →
      (∀ i ∈ s, p s i ∈ Set.range f) → s.Nonempty → Function.Surjective f) ∧
    (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ b {0} = f ∘ b s →
      ∀ v ∈ E, Set.range (f ∘ b s) ⊆ Set.range v → (∀ j ∈ s, f (p s j) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ b (insert i s) = f ∘ b s ∧
        g (p (insert i s) i) = c a ∧ ∀ j ∈ s, g (p (insert i s) j) = f (p s j)))

/- Verify finite agreement on every proper face, for a prescribed compatible boundary with
jointly realizable marked points. -/
def H3 : Prop :=
  ∀ (K : FirstOrder.Language.{0,0}) (U : K.Theory) [K.Structure ℕ],
    K.card ≤ ℵ₀ → U.IsComplete → ℕ ⊨ U → IsAtomicModel K ℕ →
    (∀ n : ℕ, AtomicCategorical U (ℵ_ n)) →
    let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f}
    let F := Finset ℕ
    ∀ (d : F → F → ℕ → ℕ) (a : ℕ),
    let b := fun s => d ∅ s
    let p := fun s i => d {i} s a
    (∀ f ∈ E, ∀ k ∈ E, ∀ y ∈ E, ∀ z ∈ E, y ∘ b {0} = f ∘ k → z ∘ b {0} = f ∘ k →
      y a ∉ Set.range f → z a ∉ Set.range f → ∀ n : ℕ,
      ∃ w ∈ E, w (y a) = z a ∧ ∀ i < n, w (f i) = f i) →
    ((∀ s t, s ⊆ t → d s t ∈ E) ∧
    (∀ s, d s s = id) ∧
    (∀ s t u, s ⊆ t → t ⊆ u → d t u ∘ d s t = d s u) ∧
    (∀ (s t : F) (r : ℕ → ℕ), s ⊆ t → StrictMonoOn r t → d (s.image r) (t.image r) = d s t) ∧
    a ∉ Set.range (b {0}) ∧
    (∀ s, Set.InjOn (p s) ↑s) ∧
    (∀ s f, f ∈ E → (∀ t, t ⊂ s → Set.range (d t s) ⊆ Set.range f) →
      (∀ i ∈ s, p s i ∈ Set.range f) → s.Nonempty → Function.Surjective f) ∧
    (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ b {0} = f ∘ b s →
      ∀ v ∈ E, Set.range (f ∘ b s) ⊆ Set.range v → (∀ j ∈ s, f (p s j) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ b (insert i s) = f ∘ b s ∧
        g (p (insert i s) i) = c a ∧ ∀ j ∈ s, g (p (insert i s) j) = f (p s j))) →
    ∀ (s : F), 2 ≤ s.card → ∀ (x : F → ℕ → ℕ) (u : ℕ → ℕ), u ∈ E →
      (∀ t, t ⊂ s → x t ∈ E ∧ x t ∘ b t = u ∘ b s ∧
        (∀ i ∈ t, x t (p t i) = u (p s i))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∀ n : ℕ, ∃ g ∈ E, ∀ t, t ⊂ s → ∀ i < n, g (d t s i) = x t i

/- Find a finite amount of boundary agreement sufficient to preserve a given initial segment
while matching arbitrarily much of another embedding on the faces. -/
def H4 : Prop :=
  ∀ (K : FirstOrder.Language.{0,0}) (U : K.Theory) [K.Structure ℕ],
    K.card ≤ ℵ₀ → U.IsComplete → ℕ ⊨ U → IsAtomicModel K ℕ →
    (∀ n : ℕ, AtomicCategorical U (ℵ_ n)) →
    let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f}
    let F := Finset ℕ
    ∀ (d : F → F → ℕ → ℕ) (a : ℕ),
    let b := fun s => d ∅ s
    let p := fun s i => d {i} s a
    (∀ f ∈ E, ∀ k ∈ E, ∀ y ∈ E, ∀ z ∈ E, y ∘ b {0} = f ∘ k → z ∘ b {0} = f ∘ k →
      y a ∉ Set.range f → z a ∉ Set.range f → ∀ n : ℕ,
      ∃ w ∈ E, w (y a) = z a ∧ ∀ i < n, w (f i) = f i) →
    ((∀ s t, s ⊆ t → d s t ∈ E) ∧
    (∀ s, d s s = id) ∧
    (∀ s t u, s ⊆ t → t ⊆ u → d t u ∘ d s t = d s u) ∧
    (∀ (s t : F) (r : ℕ → ℕ), s ⊆ t → StrictMonoOn r t → d (s.image r) (t.image r) = d s t) ∧
    a ∉ Set.range (b {0}) ∧
    (∀ s, Set.InjOn (p s) ↑s) ∧
    (∀ s f, f ∈ E → (∀ t, t ⊂ s → Set.range (d t s) ⊆ Set.range f) →
      (∀ i ∈ s, p s i ∈ Set.range f) → s.Nonempty → Function.Surjective f) ∧
    (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ b {0} = f ∘ b s →
      ∀ v ∈ E, Set.range (f ∘ b s) ⊆ Set.range v → (∀ j ∈ s, f (p s j) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ b (insert i s) = f ∘ b s ∧
        g (p (insert i s) i) = c a ∧ ∀ j ∈ s, g (p (insert i s) j) = f (p s j))) →
    ∀ (s : F), 2 ≤ s.card → ∀ n : ℕ, ∃ m : ℕ, ∀ u ∈ E, ∀ v ∈ E,
      (∀ t, t ⊂ s → ∀ i < m, u (d t s i) = v (d t s i)) →
      ∀ k : ℕ, ∃ w ∈ E, (∀ i < n, w i = u i) ∧
        ∀ t, t ⊂ s → ∀ i < k, w (d t s i) = v (d t s i)

lemma atomBelow (f : M ↪ₑ[L] N) (h : IsAtomicModel L N) : IsAtomicModel L M := by
  intro n a
  obtain ⟨φ,hφ,hiso⟩ := h n (f ∘ a)
  refine ⟨φ,(f.map_formula φ a).mp hφ,?_⟩
  intro ψ hψ b hb
  exact (f.map_formula ψ b).mp (hiso ψ ((f.map_formula ψ a).mpr hψ) (f ∘ b)
    ((f.map_formula φ b).mpr hb))

lemma cutDown (hL : L.card ≤ ℵ₀) (s : Set M) (h : s.Countable) (hM : ℵ₀ ≤ #M) :
    ∃ S : L.ElementarySubstructure M, s ⊆ S ∧ #S = ℵ₀ := by
  obtain ⟨S, hs, hc⟩ := L.exists_elementarySubstructure_card_eq s (ℵ₀ : Cardinal.{w}) le_rfl
    (by simpa using mk_le_aleph0_iff.mpr h.to_subtype) (by simpa using hL) (by simpa using hM)
  exact ⟨S, hs, by simpa using hc⟩

/- Replace the countable language by an equivalent small one, arity by arity. -/
lemma recode (hL : L.card ≤ ℵ₀) :
    ∃ K : FirstOrder.Language.{0,0}, K.card ≤ ℵ₀ ∧ Nonempty (L ≃ᴸ K) := by
  have : Countable L.Symbols := mk_le_aleph0_iff.mp hL
  have hf (n : ℕ) : Countable (L.Functions n) :=
    Function.Injective.countable (f := fun x => (⟨n,x⟩ : Σ i, L.Functions i)) (by simp [Function.Injective])
  have hr (n : ℕ) : Countable (L.Relations n) :=
    Function.Injective.countable (f := fun x => (Sum.inr ⟨n,x⟩ : L.Symbols)) (by simp [Function.Injective])
  let K : FirstOrder.Language.{0,0} :=
    ⟨fun i => Shrink.{0} (L.Functions i), fun i => Shrink.{0} (L.Relations i)⟩
  let f (i : ℕ) : L.Functions i ≃ K.Functions i := equivShrink _
  let g (i : ℕ) : L.Relations i ≃ K.Relations i := equivShrink _
  have (i : ℕ) : Countable (K.Functions i) := (f i).countable_iff.mp (hf i)
  have (i : ℕ) : Countable (K.Relations i) := (g i).countable_iff.mp (hr i)
  refine ⟨K, mk_le_aleph0_iff.mpr (by unfold Language.Symbols; infer_instance),
    ⟨⟨⟨fun {i} => f i, fun {i} => g i⟩, ⟨fun {i} => (f i).symm, fun {i} => (g i).symm⟩,
      ?_, ?_⟩⟩⟩ <;> simp [LHom.comp, LHom.id] <;> exact ⟨rfl,rfl⟩

variable {K : FirstOrder.Language.{0,0}} {B C : Type}

lemma ontoFormula (s : L ≃ᴸ K) (n : ℕ) :
    Function.Surjective (s.toLHom.onFormula (α := Fin n)) :=
  (s.onBoundedFormula (n := 0) (α := Fin n)).surjective

lemma atomTransfer [K.Structure B] (s : L ≃ᴸ K) (e : M ≃ B)
    (h : ∀ {n} (φ : L.Formula (Fin n)) (v : Fin n → M),
      (s.toLHom.onFormula φ).Realize (e ∘ v) ↔ φ.Realize v) :
    IsAtomicModel L M ↔ IsAtomicModel K B := by
  constructor
  · intro hm n a
    obtain ⟨φ,hφ,hiso⟩ := hm n (e.symm ∘ a)
    refine ⟨s.toLHom.onFormula φ, by simpa [Function.comp_def] using (h φ _).2 hφ, ?_⟩
    intro ψ hψ b hb
    obtain ⟨θ,rfl⟩ := ontoFormula s n ψ
    have liftf (χ : L.Formula (Fin n)) (u : Fin n → B) :
        (s.toLHom.onFormula χ).Realize u ↔ χ.Realize (e.symm ∘ u) := by
      simpa [Function.comp_def] using h χ (e.symm ∘ u)
    exact (liftf θ b).2 (hiso θ ((liftf θ a).1 hψ) _ ((liftf φ b).1 hb))
  · intro hb n a
    obtain ⟨φ,hφ,hiso⟩ := hb n (e ∘ a)
    obtain ⟨θ,rfl⟩ := ontoFormula s n φ
    refine ⟨θ,(h θ _).mp hφ, ?_⟩
    intro ψ hψ b hθ
    exact (h ψ b).mp (hiso _ ((h ψ _).mpr hψ) _ ((h θ _).mpr hθ))

lemma lowerCopy (s : L ≃ᴸ K) (e : M ≃ B) (t : M ⊨ T) :
    ∃ (_ : K.Structure B), B ⊨ s.toLHom.onTheory T ∧
    ∀ {n} (φ : L.Formula (Fin n)) (v : Fin n → M),
      (s.toLHom.onFormula φ).Realize (e ∘ v) ↔ φ.Realize v := by
  let : K.Structure M := s.invLHom.reduct M
  let : K.Structure B := e.inducedStructure (L := K)
  refine ⟨inferInstance, ?_, ?_⟩
  · apply ((e.inducedStructureEquiv (L := K)).toElementaryEmbedding.theory_model_iff _).mp
    rw [Theory.model_iff]
    rintro _ ⟨φ,hφ,rfl⟩
    have hh : s.invLHom.onSentence (s.toLHom.onSentence φ) = φ :=
      (s.onBoundedFormula (n := 0) (α := Empty)).symm_apply_apply φ
    rw [← s.invLHom.realize_onSentence (M := M), hh]
    exact (Theory.model_iff T).mp t φ hφ
  intro n φ v
  have hh : s.invLHom.onFormula (s.toLHom.onFormula φ) = φ :=
    (s.onBoundedFormula (n := 0) (α := Fin n)).symm_apply_apply φ
  exact ((e.inducedStructureEquiv (L := K)).toElementaryEmbedding.map_formula _ _).trans
    ((s.invLHom.realize_onFormula _).symm.trans (by rw [hh]))

lemma upperCopy [K.Structure B] (s : L ≃ᴸ K) {A : Type w}
    (e : A ≃ B) (t : B ⊨ s.toLHom.onTheory T) :
    ∃ (_ : L.Structure A), A ⊨ T ∧
    ∀ {n} (φ : L.Formula (Fin n)) (v : Fin n → A),
      (s.toLHom.onFormula φ).Realize (e ∘ v) ↔ φ.Realize v := by
  let _ : L.Structure B := s.toLHom.reduct B
  let _ : L.Structure A := e.symm.inducedStructure (L := L)
  let u : A ≃[L] B := (e.symm.inducedStructureEquiv (L := L)).symm
  exact ⟨inferInstance, (u.toElementaryEmbedding.theory_model_iff _).mpr
    ((s.toLHom.onTheory_model _).mp t), fun {_} φ v =>
    (s.toLHom.realize_onFormula φ).trans (u.toElementaryEmbedding.map_formula φ v)⟩

lemma shiftCats (s : L ≃ᴸ K) (h : ∀ n : ℕ, AtomicCategorical T (ℵ_ n)) :
    ∀ n : ℕ, AtomicCategorical (s.toLHom.onTheory T) (ℵ_ n) := by
  intro n
  constructor
  · obtain ⟨X,S,t,a,c⟩ := (h n).1
    let B := (ℵ_ n : Cardinal.{0}).out
    obtain ⟨e⟩ : Nonempty (X ≃ B) :=
      lift_mk_eq'.mp (by simp [B,c,lift_aleph])
    obtain ⟨_,t',r⟩ := lowerCopy s e t
    exact ⟨B, inferInstance, t', (atomTransfer s e r).mp a, mk_out _⟩
  intro X Y _ _ t u a b c d
  let e := (Equiv.ulift : ULift.{w} X ≃ X)
  let f := (Equiv.ulift : ULift.{w} Y ≃ Y)
  obtain ⟨_,t',r⟩ := upperCopy s e t
  obtain ⟨_,u',q⟩ := upperCopy s f u
  obtain ⟨i⟩ := (h n).2 _ _ t' u' ((atomTransfer s e r).mpr a) ((atomTransfer s f q).mpr b)
    (by simp [c,lift_aleph]) (by simp [d,lift_aleph])
  let j := e.symm.trans (i.toEquiv.trans f)
  have z : ∀ {m} (φ : K.Formula (Fin m)) (x : Fin m → X), φ.Realize (j ∘ x) ↔ φ.Realize x := by
    intro m φ x
    obtain ⟨ψ,rfl⟩ := ontoFormula s m φ
    have p := (q ψ (i ∘ (e.symm ∘ x))).trans ((i.toElementaryEmbedding.map_formula ψ _).trans
      (r ψ (e.symm ∘ x)).symm)
    rw [← Function.comp_assoc (⇑e) (⇑e.symm) x, e.self_comp_symm, Function.id_comp] at p
    exact p
  let j' : X ↪ₑ[K] Y := ⟨j, @z⟩
  exact ⟨⟨j,fun {_} _ _ => j'.map_fun _ _,fun {_} _ _ => j'.map_rel _ _⟩⟩

section Charts
open Set
variable {X : Type w} {C : Set (ℕ → X)} {E : Set (ℕ → ℕ)}
  {d : Finset ℕ → Finset ℕ → ℕ → ℕ} {a : ℕ}

lemma directedFinite {ι : Type*} [Nonempty ι] {R : ι → Set X}
    (hd : Directed (· ⊆ ·) R) {s : Set X} (hf : s.Finite) (hs : s ⊆ ⋃ i, R i) :
    ∃ i, s ⊆ R i := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary _, empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨i,hi⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs (mem_insert _ _))
    obtain ⟨k,hik,hjk⟩ := hd i j
    exact ⟨k, insert_subset (hjk hj) (hi.trans hik)⟩

lemma countHull (r : Set X) (hr : r.Countable) (F : Finset X → Set X)
    (hc : ∀ s, (F s).Countable) :
    ∃ W : Set X, W.Countable ∧ r ⊆ W ∧ ∀ s : Finset X, ↑s ⊆ W → F s ⊆ W := by
  classical
  let step (B : Set X) := B ∪ ⋃ s : Finset B, F (s.image (Subtype.val : B → X))
  let A : ℕ → Set X := Nat.rec r (fun _ S => step S)
  have ac (n) : (A n).Countable := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      have : Countable ↥(A n) := ih.to_subtype
      exact ih.union (countable_iUnion fun i => hc _)
  have am : Monotone A := monotone_nat_of_le_succ (fun n => subset_union_left)
  refine ⟨⋃ n, A n, countable_iUnion ac, subset_iUnion A 0, ?_⟩
  intro s hs
  obtain ⟨n, hn⟩ := directedFinite am.directed_le s.finite_toSet hs
  have he : (s.attach.image (fun i => (⟨i.val, hn i.prop⟩ : A n))).image
      (Subtype.val : A n → X) = s := by
    ext x
    simp
    exact fun h => hn h
  apply subset_iUnion_of_subset (n+1)
  refine subset_union_of_subset_right ?_ _
  apply subset_iUnion_of_subset (s.attach.image (fun i => (⟨i.val, hn i.prop⟩ : A n)))
  rw [he]

/- Close a countable set containing an exterior point under two choices of charts. This reflects
a proper inclusion together with the common base. -/
lemma reflectPair (P : Set X) {b : ℕ → X} (hb : b ∈ C) (hbp : range b ⊆ P)
    (hP : P ≠ Set.univ) (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    (hdir : ∀ s : Finset X, ↑s ⊆ P → ∃ f ∈ C, ↑s ⊆ range f ∧ range f ⊆ P) :
    ∃ W : Set X, W.Countable ∧ range b ⊆ W ∧ W ∩ P ⊂ W ∧
      ∀ A ∈ ({W ∩ P,W} : Set (Set X)), ∀ s : Finset X, ↑s ⊆ A →
        ∃ f ∈ C, ↑s ⊆ range f ∧ range f ⊆ A := by
  classical
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem P).mp hP
  choose u hu hsu using fun s : Finset X => hcov _ s.countable_toSet
  have vaux (s : Finset X) : ∃ f ∈ C, range f ⊆ P ∧ (↑s ⊆ P → ↑s ⊆ range f) := by
    by_cases h : ↑s ⊆ P
    · obtain ⟨f,hf,hs,hfp⟩ := hdir s h
      exact ⟨f,hf,hfp,fun _ => hs⟩
    exact ⟨b,hb,hbp,fun hs => (h hs).elim⟩
  choose v hv hvp hsv using vaux
  obtain ⟨W,hw,hsub,hf⟩ := countHull (insert x (range b)) ((countable_range b).insert x)
    (fun s => range (u s) ∪ range (v s)) (fun _ => (countable_range _).union (countable_range _))
  refine ⟨W,hw,(subset_insert _ _).trans hsub,⟨inter_subset_left,fun h => hx
    (h (hsub (mem_insert _ _))).2⟩,?_⟩
  intro A hA s hs
  rcases (show A = W ∩ P ∨ A = W from hA) with rfl|rfl
  · exact ⟨v s,hv s,hsv s (hs.trans inter_subset_right),
      subset_inter (subset_union_right.trans (hf s (hs.trans inter_subset_left))) (hvp s)⟩
  · exact ⟨u s,hu s,hsu s,subset_union_left.trans (hf s hs)⟩

lemma outsideCopy (hin : ∀ c ∈ C, Function.Injective c)
    (hcomp : ∀ c ∈ C, ∀ e, c ∘ e ∈ C ↔ e ∈ E)
    (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    {b : ℕ → X} (hb : b ∈ C)
    (hnew :     (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : Finset ℕ, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ d ∅ {0} = b₀ ∧ c a ∈ V ∧ c a ∉ U))
    (P : Set X) (hbp : range b ⊆ P) (hP : P ≠ Set.univ)
    (hdir : ∀ s : Finset X, ↑s ⊆ P → ∃ f ∈ C, ↑s ⊆ range f ∧ range f ⊆ P) :
    ∃ c ∈ C, c ∘ d ∅ {0} = b ∧ c a ∉ P := by
  classical
  obtain ⟨W,hw,hbw,hlt,hf⟩ := reflectPair P hb hbp hP hcov hdir
  obtain ⟨k,hk,hkW⟩ := hcov W hw
  have ik := hin k hk
  obtain ⟨g,hg⟩ := range_subset_range_iff_exists_comp.mp (hbw.trans hkW)
  have hge : g ∈ E := (hcomp k hk _).mp (hg ▸ hb)
  have lift (A : Set X) (ha : A ⊆ W) (ha' : A ∈ ({W ∩ P,W} : Set (Set X)))
      (s : Finset ℕ) (hs : ↑s ⊆ k ⁻¹' A) :
      ∃ f ∈ E, ↑s ⊆ range f ∧ range f ⊆ k ⁻¹' A := by
    obtain ⟨u,hu,hsu,hua⟩ := hf A ha' (s.image k) (by
      rw [Finset.coe_image]
      exact image_subset_iff.mpr hs)
    obtain ⟨f,rfl⟩ := range_subset_range_iff_exists_comp.mp (hua.trans (ha.trans hkW))
    refine ⟨f,(hcomp k hk _).mp hu, ?_, range_subset_iff.mpr (fun i => hua ⟨i,rfl⟩)⟩
    intro i hi
    obtain ⟨j,hj⟩ := hsu (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact ⟨j,ik hj⟩
  have lt' : k ⁻¹' (W ∩ P) ⊂ k ⁻¹' W := by
    refine ⟨preimage_mono hlt.1, fun h => hlt.2 ?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := hkW hy
    exact h (show i ∈ k ⁻¹' W from hy)
  have hu : range g ⊆ k ⁻¹' (W ∩ P) := by
    rw [← image_subset_iff, ← range_comp, ← hg]
    exact subset_inter hbw hbp
  obtain ⟨c,hc,hcg,hv,hu'⟩ := hnew g hge _ _ hu lt' (by
    intro A hA
    rcases (show A = _ ∨ A = _ from hA) with rfl|rfl
    · exact lift _ inter_subset_left (by simp)
    · exact lift _ Subset.rfl (by simp))
  exact ⟨k ∘ c,(hcomp k hk c).mpr hc,by rw [Function.comp_assoc,hcg,← hg],
    fun h => hu' ⟨hv,h⟩⟩

lemma addPoint (hin : ∀ c ∈ C, Function.Injective c)
    (hcomp : ∀ c ∈ C, ∀ e, c ∘ e ∈ C ↔ e ∈ E)
    (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    (hfresh :     (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ d ∅ {0} = f ∘ d ∅ s →
      ∀ v ∈ E, Set.range (f ∘ d ∅ s) ⊆ Set.range v → (∀ j ∈ s, f (d {j} s a) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ d ∅ (insert i s) = f ∘ d ∅ s ∧
        g (d {i} (insert i s) a) = c a ∧ ∀ j ∈ s, g (d {j} (insert i s) a) = f (d {j} s a)))
    {b c u v : ℕ → X} {s : Finset ℕ} {i : ℕ} (hi : i ∉ s)
    (hu : u ∈ C) (hc : c ∈ C) (hv : v ∈ C)
    (hub : u ∘ d ∅ s = b) (hcb : c ∘ d ∅ {0} = b)
    (hbv : range b ⊆ range v) (hsv : ∀ j ∈ s, u (d {j} s a) ∈ range v) (hca : c a ∉ range v) :
    ∃ g ∈ C, g ∘ d ∅ (insert i s) = b ∧ g (d {i} (insert i s) a) = c a ∧
      ∀ j ∈ s, g (d {j} (insert i s) a) = u (d {j} s a) := by
  obtain ⟨k,hk,hkS⟩ := hcov _ (((countable_range u).union (countable_range c)).union
    (countable_range v))
  obtain ⟨f,rfl⟩ := range_subset_range_iff_exists_comp.mp
    (subset_union_left.trans (subset_union_left.trans hkS) : range u ⊆ _)
  obtain ⟨t,rfl⟩ := range_subset_range_iff_exists_comp.mp
    (subset_union_right.trans (subset_union_left.trans hkS) : range c ⊆ _)
  obtain ⟨w,rfl⟩ := range_subset_range_iff_exists_comp.mp
    (subset_union_right.trans hkS : range v ⊆ _)
  have ik := hin k hk
  subst b
  obtain ⟨g,hg,hgb,hgi,hgj⟩ := hfresh s i hi f ((hcomp k hk _).mp hu) t
    ((hcomp k hk _).mp hc) (ik.comp_left hcb) w ((hcomp k hk _).mp hv)
    (by
      rintro _ ⟨m,rfl⟩
      obtain ⟨j,hj⟩ := hbv ⟨m,rfl⟩
      exact ⟨j,ik hj⟩)
    (by
      intro j hj
      obtain ⟨m,hm⟩ := hsv j hj
      exact ⟨m, ik hm⟩)
    (fun ⟨m,hm⟩ => hca ⟨m,congrArg k hm⟩)
  exact ⟨k ∘ g,(hcomp k hk _).mpr hg,congrArg (fun e => k ∘ e) hgb,congrArg k hgi,
    fun j hj => congrArg k (hgj j hj)⟩

/- Maximize the set of points whose finite injective enumerations lift to charts. If a union
containing them is proper, a fresh point extends every enumeration. -/
lemma spanning (hin : ∀ c ∈ C, Function.Injective c)
    (hcomp : ∀ c ∈ C, ∀ e, c ∘ e ∈ C ↔ e ∈ E)
    (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    {b : ℕ → X} (hb : b ∈ C) (hid : ∀ s, d s s = id)
    (hfresh :     (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ d ∅ {0} = f ∘ d ∅ s →
      ∀ v ∈ E, Set.range (f ∘ d ∅ s) ⊆ Set.range v → (∀ j ∈ s, f (d {j} s a) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ d ∅ (insert i s) = f ∘ d ∅ s ∧
        g (d {i} (insert i s) a) = c a ∧ ∀ j ∈ s, g (d {j} (insert i s) a) = f (d {j} s a)))
    (hnew :     (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : Finset ℕ, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ d ∅ {0} = b₀ ∧ c a ∈ V ∧ c a ∉ U)) :
    ∃ B : Set X, (∀ (s : Finset ℕ) (x : ℕ → X), InjOn x ↑s → (∀ i ∈ s, x i ∈ B) →
        ∃ u ∈ C, u ∘ d ∅ s = b ∧ ∀ i ∈ s, u (d {i} s a) = x i) ∧
      ∀ P : Set X, range b ⊆ P → B ⊆ P →
        (∀ t : Finset X, ↑t ⊆ P → ∃ f ∈ C, range b ⊆ range f ∧ ↑t ⊆ range f ∧ range f ⊆ P) →
        P = Set.univ := by
  classical
  let D : Set (Set X) := {B | ∀ (s : Finset ℕ) (x : ℕ → X), InjOn x ↑s → (∀ i ∈ s, x i ∈ B) →
        ∃ u ∈ C, u ∘ d ∅ s = b ∧ ∀ i ∈ s, u (d {i} s a) = x i}
  have h0 : ∅ ∈ D := by
    intro s x _ hx
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => hx i hi)
    subst s
    exact ⟨b,hb,by rw [hid]; rfl, by simp⟩
  obtain ⟨B,_,hB,hm⟩ := zorn_subset_nonempty D (by
    intro W hW hchain hn
    refine ⟨⋃ i : W, (i.val : Set X),?_,fun s hs => subset_iUnion (fun i : W => i.val) (⟨s,hs⟩ : W)⟩
    intro s x hi hx
    have : Nonempty W := hn.to_subtype
    have hd : Directed (· ⊆ ·) (fun i : W => i.val) := by
      intro i j
      obtain ⟨k,hk,hik,hjk⟩ := hchain.directedOn i i.prop j j.prop
      exact ⟨⟨k,hk⟩,hik,hjk⟩
    obtain ⟨i,hi'⟩ := directedFinite hd (s.finite_toSet.image x) (image_subset_iff.mpr hx)
    exact hW i.prop s x hi (fun j hj => hi' ⟨j,hj,rfl⟩)) ∅ h0
  refine ⟨B,hB,?_⟩
  intro P hbp hBp hroot
  by_contra hP
  obtain ⟨c,hc,hcb,hca⟩ := outsideCopy hin hcomp hcov hb hnew P hbp hP (by
    intro s hs
    obtain ⟨v,hv,_,hsv,hvp⟩ := hroot s hs
    exact ⟨v,hv,hsv,hvp⟩)
  have extend : insert (c a) B ∈ D := by
    intro s x hi hx
    by_cases h : ∃ i ∈ s, x i = c a
    · obtain ⟨i,his,hix⟩ := h
      let t := s.erase i
      have ht (j) (hj : j ∈ t) : x j ∈ B := by
        obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
        exact (hx j hjs).resolve_left fun h' => hne (hi hjs his (h'.trans hix.symm))
      obtain ⟨u,hu,hub,huv⟩ := hB t x (hi.mono (Finset.erase_subset _ _)) ht
      obtain ⟨v,hv,hbv,hsv,hvp⟩ := hroot (t.image x) (by
        rw [Finset.coe_image]
        exact image_subset_iff.mpr fun j hj => hBp (ht j hj))
      obtain ⟨g,hg,hgb,hgi,hgj⟩ := addPoint hin hcomp hcov hfresh
        (Finset.notMem_erase i s) hu hc hv hub hcb hbv (by
          intro j hj
          rw [huv j hj]
          exact hsv (Finset.mem_image.mpr ⟨j,hj,rfl⟩)) (fun h => hca (hvp h))
      rw [Finset.insert_erase his] at hgb hgi hgj
      refine ⟨g,hg,hgb,?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j; exact hgi.trans hix.symm
      have hjt : j ∈ t := Finset.mem_erase.mpr ⟨hji,hj⟩
      exact (hgj j hjt).trans (huv j hjt)
    exact hB s x hi fun j hj => (hx j hj).resolve_left fun h' => h ⟨j,hj,h'⟩
  exact hca (hBp (hm extend (subset_insert _ _) (mem_insert _ _)))

lemma fillCharts (hin : ∀ c ∈ C, Function.Injective c)
    (hcomp : ∀ c ∈ C, ∀ e, c ∘ e ∈ C ↔ e ∈ E)
    (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    (hfill : ∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → ℕ) (u : ℕ → ℕ), u ∈ E →
      (∀ t, t ⊂ s → x t ∈ E ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ E, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t) :
    ∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → X) (u : ℕ → X), u ∈ C →
      (∀ t, t ⊂ s → x t ∈ C ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ C, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t := by
  intro s x u hu ht hr
  have lift (t) : ∃ v ∈ C, t ⊂ s → v = x t := by
    by_cases h : t ⊂ s
    · exact ⟨x t,(ht t h).1,fun _ => rfl⟩
    exact ⟨u,hu,fun q => (h q).elim⟩
  choose v hv hvx using lift
  obtain ⟨k,hk,h⟩ := hcov _ ((countable_range u).union
    (countable_iUnion fun t => countable_range (v t)))
  have ik := hin k hk
  obtain ⟨m,rfl⟩ := range_subset_range_iff_exists_comp.mp (subset_union_left.trans h)
  choose y hy using fun t => range_subset_range_iff_exists_comp.mp
    ((subset_iUnion (fun j => range (v j)) t).trans (subset_union_right.trans h))
  have he (t) (hs : t ⊂ s) : k ∘ y t = x t := (hy t).symm.trans (hvx t hs)
  obtain ⟨g,hg,hgb,hgi,hgt⟩ := hfill s y m ((hcomp k hk m).mp hu) (by
    intro t hs
    refine ⟨(hcomp k hk _).mp ((hy t) ▸ hv t), ik.comp_left ?_,?_⟩
    · dsimp only
      rw [← Function.comp_assoc, he t hs]
      exact (ht t hs).2.1
    intro i hi
    apply ik
    rw [← Function.comp_apply (f := k), he t hs]
    exact (ht t hs).2.2 i hi) (by
      intro r t hrt hts
      apply ik.comp_left
      dsimp only
      rw [← Function.comp_assoc, he t hts, he r (lt_of_le_of_lt hrt hts)]
      exact hr r t hrt hts)
  refine ⟨k ∘ g,(hcomp k hk _).mpr hg,congrArg (fun z => k ∘ z) hgb,
    fun i hi => congrArg k (hgi i hi),?_⟩
  intro t hts
  rw [Function.comp_assoc,hgt t hts, he t hts]

variable {I : Type w} [LinearOrder I]

lemma labelFinite (s : Finset I) : ∃ r : I → ℕ, StrictMonoOn r s := by
  let e := (s.orderIsoOfFin rfl).symm
  refine ⟨fun i => if h : i ∈ s then (e ⟨i,h⟩).val else 0, ?_⟩
  intro i hi j hj h
  simp only [dif_pos (show i ∈ s from hi), dif_pos (show j ∈ s from hj)]
  exact e.strictMono (show (⟨i,hi⟩ : s) < ⟨j,hj⟩ from h)

lemma relabel (hd : ∀ (s t : Finset ℕ) (r : ℕ → ℕ), s ⊆ t →
    StrictMonoOn r t → d (s.image r) (t.image r) = d s t)
    {s t : Finset I} (hst : s ⊆ t) {f g : I → ℕ} (hf : StrictMonoOn f t) (hg : StrictMonoOn g t) :
    d (s.image f) (t.image f) = d (s.image g) (t.image g) := by
  classical
  let r (n) := if h : ∃ i ∈ t, f i = n then g h.choose else 0
  have hr (i) (hi : i ∈ t) : r (f i) = g i := by
    have h : ∃ j ∈ t, f j = f i := ⟨i,hi,rfl⟩
    simp only [r,dif_pos h]
    exact congrArg g (hf.injOn h.choose_spec.1 hi h.choose_spec.2)
  have hm : StrictMonoOn r (t.image f) := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [hr i hi,hr j hj]
    exact hg hi hj ((hf.lt_iff_lt hi hj).mp h)
  have hi (u : Finset I) (hu : u ⊆ t) : (u.image f).image r = u.image g := by
    rw [Finset.image_image]
    exact Finset.image_congr fun i h => hr i (hu h)
  exact (by rw [← hd _ _ r (Finset.image_subset_image hst) hm, hi s hst, hi t Subset.rfl])

lemma assemble {Y : Type*} [Nonempty Y] (P : Finset I → Y → Prop)
    (R : Finset I → Finset I → Y → Y → Prop)
    (step : ∀ s (x : Finset I → Y), (∀ t, t ⊂ s → P t (x t)) →
      (∀ r t, r ⊂ t → t ⊂ s → R r t (x r) (x t)) →
      ∃ y, P s y ∧ ∀ t, t ⊂ s → R t s (x t) y) :
    ∃ x : Finset I → Y, (∀ s, P s (x s)) ∧ ∀ r s, r ⊂ s → R r s (x r) (x s) := by
  classical
  let Q (s) (z : Finset I → Y) (y) := P s y ∧ ∀ t, t ⊂ s → R t s (z t) y
  let F (s : Finset I) (f : ∀ t, t ⊂ s → Y) : Y :=
    Classical.epsilon (Q s (fun t => if h : t ⊂ s then f t h else Classical.arbitrary _))
  let x := fun s : Finset I => s.strongInductionOn (p := fun _ => Y) F
  have hx (s) : Q s x (x s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let z (t : Finset I) := if _ : t ⊂ s then x t else Classical.arbitrary Y
      have hz (t) (h : t ⊂ s) : z t = x t := by simp [z,h]
      have eq : x s = Classical.epsilon (Q s z) :=
        Finset.strongInductionOn_eq (p := fun _ => Y) s F
      rw [eq]
      have hp : ∃ y, Q s z y := step s z (by
        intro t h
        rw [hz t h]
        exact (ih t h).1) (by
        intro r t hrt hts
        rw [hz r (lt_trans hrt hts), hz t hts]
        exact (ih t hts).2 r hrt)
      have h := Classical.epsilon_spec hp
      exact ⟨h.1,fun t ht => by rw [← hz t ht]; exact h.2 t ht⟩
  exact ⟨x,fun s => (hx s).1,fun r s h => (hx s).2 r h⟩

/- Use the local lifting condition at each finite support. Transport the faces along a single
enumeration of that support before applying the condition. -/
lemma assembledCharts [Nonempty I] (hfill : ∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → X) (u : ℕ → X), u ∈ C →
      (∀ t, t ⊂ s → x t ∈ C ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ C, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t)
    {b : ℕ → X} {B : Set X} (hB : ∀ (s : Finset ℕ) (x : ℕ → X), InjOn x ↑s → (∀ i ∈ s, x i ∈ B) →
        ∃ u ∈ C, u ∘ d ∅ s = b ∧ ∀ i ∈ s, u (d {i} s a) = x i)
    (v : I → X) (hv : Function.Injective v) (hvr : range v ⊆ B)
    (D : Finset I → Finset I → ℕ → ℕ) (hid : ∀ s, D s s = id)
    (hD : ∀ s : Finset I, ∃ f : I → ℕ, InjOn f ↑s ∧
      ∀ r t, r ⊆ t → t ⊆ s → D r t = d (r.image f) (t.image f)) :
    ∃ x : Finset I → ℕ → X, (∀ s, x s ∈ C ∧ x s ∘ D ∅ s = b ∧
      ∀ i ∈ s, x s (D {i} s a) = v i) ∧ ∀ r s, r ⊆ s → x s ∘ D r s = x r := by
  classical
  let P (s : Finset I) (u : ℕ → X) := u ∈ C ∧ u ∘ D ∅ s = b ∧
    ∀ i ∈ s, u (D {i} s a) = v i
  let R (r s : Finset I) (u y : ℕ → X) := y ∘ D r s = u
  have : Nonempty (ℕ → X) := ⟨b⟩
  suffices step : ∀ s (x : Finset I → ℕ → X), (∀ t, t ⊂ s → P t (x t)) →
      (∀ r t, r ⊂ t → t ⊂ s → R r t (x r) (x t)) →
      ∃ y, P s y ∧ ∀ t, t ⊂ s → R t s (x t) y by
    obtain ⟨x,hx,hr⟩ := assemble P R step
    refine ⟨x,hx,?_⟩
    intro r s h
    rcases eq_or_ssubset_of_subset h with rfl | ht
    · rw [hid]; rfl
    exact hr _ _ ht
  intro s x hx hr
  obtain ⟨f,hf,hd⟩ := hD s
  let g := Function.invFunOn f (↑s : Set I)
  have gf (i) (hi : i ∈ s) : g (f i) = i := hf.leftInvOn_invFunOn hi
  have e (t : Finset I) (ht : t ⊆ s) : (t.image f).image g = t := by
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) fun i hi => gf i (ht hi)).trans t.image_id
  have e' (t : Finset ℕ) (ht : t ⊆ s.image f) : (t.image g).image f = t := by
    rw [Finset.image_image]
    refine (Finset.image_congr (g := id) ?_).trans t.image_id
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ht hj)
    simp [gf i hi]
  have gs (t) (ht : t ⊂ s.image f) : t.image g ⊂ s := by
    have h := Finset.image_subset_image (f := g) ht.1
    rw [e s Subset.rfl] at h
    exact Finset.ssubset_iff_subset_ne.mpr ⟨h,fun eq => ht.2 (by rw [← eq,e' t ht.1])⟩
  obtain ⟨u,hu,hub,hup⟩ := hB (s.image f) (v ∘ g) (by
    intro i hi j hj he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply congrArg f
    simpa [gf p hp,gf q hq] using hv he) (fun i _ => hvr ⟨g i,rfl⟩)
  obtain ⟨y,hy,hyb,hyp,hyt⟩ := hfill (s.image f) (fun t => x (t.image g)) u hu (by
    intro t ht
    have h := gs t ht
    obtain ⟨h1,h2,h3⟩ := hx _ h
    rw [hd _ _ (Finset.empty_subset _) h.1,Finset.image_empty,e' t ht.1] at h2
    refine ⟨h1,h2.trans hub.symm,?_⟩
    intro j hj
    have hg := Finset.mem_image_of_mem g hj
    have hh := h3 (g j) hg
    rw [hd _ _ (Finset.singleton_subset_iff.mpr hg) h.1,Finset.image_singleton,e' t ht.1] at hh
    obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp (ht.1 hj)
    have heq : f (g j) = j := by subst j; rw [gf i hi]
    rw [heq] at hh
    exact hh.trans (hup _ (ht.1 hj)).symm) (by
      intro r t hrt hts
      have h := gs t hts
      have h' := Finset.image_subset_image (f := g) hrt
      rw [← show D (r.image g) (t.image g) = d r t by
        rw [hd _ _ h' h.1,e' r (hrt.trans hts.1),e' t hts.1] ]
      rcases eq_or_ssubset_of_subset h' with eq | he
      · rw [eq,hid]; rfl
      exact hr _ _ he h)
  refine ⟨y,⟨hy,?_,?_⟩,?_⟩
  · rw [hd _ _ (Finset.empty_subset _) Subset.rfl,Finset.image_empty]
    exact hyb.trans hub
  · intro i hi
    rw [hd _ _ (Finset.singleton_subset_iff.mpr hi) Subset.rfl, Finset.image_singleton,
      hyp _ (Finset.mem_image_of_mem f hi),hup _ (Finset.mem_image_of_mem f hi)]
    exact congrArg v (gf i hi)
  intro t ht
  have hts : t.image f ⊂ s.image f := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.image_subset_image ht.1,fun eq => (Finset.ssubset_iff_subset_ne.mp ht).2
      (by rw [← e t ht.1, eq, e s Subset.rfl])⟩
  change y ∘ D t s = x t
  rw [hd _ _ ht.1 Subset.rfl, hyt _ hts, e t ht.1]

lemma spread (hd : ∀ (s t : Finset ℕ) (r : ℕ → ℕ), s ⊆ t →
    StrictMonoOn r t → d (s.image r) (t.image r) = d s t) :
    ∃ D : Finset I → Finset I → ℕ → ℕ, ∀ s : Finset I, ∃ f : I → ℕ, InjOn f ↑s ∧
      ∀ r t, r ⊆ t → t ⊆ s → D r t = d (r.image f) (t.image f) := by
  choose l hl using fun s : Finset I => labelFinite s
  exact ⟨fun r t => d (r.image (l t)) (t.image (l t)),fun s =>
    ⟨l s,(hl s).injOn,fun r t hrt hts => relabel hd hrt (hl t) ((hl s).mono hts)⟩⟩

lemma covered {I : Type w} {B : Set X} {b : ℕ → X}
    (hspan : ∀ P : Set X, range b ⊆ P → B ⊆ P →
        (∀ t : Finset X, ↑t ⊆ P → ∃ f ∈ C, range b ⊆ range f ∧ ↑t ⊆ range f ∧ range f ⊆ P) →
        P = Set.univ)
    {x : Finset I → ℕ → X} (hx : ∀ s, x s ∈ C)
    (hbase : ∀ s, range b ⊆ range (x s)) (hmono : Monotone fun s => range (x s))
    (hgen : ∀ y ∈ B, ∃ s, y ∈ range (x s)) :
    (⋃ s, range (x s)) = Set.univ := by
  apply hspan _ ((hbase ∅).trans (subset_iUnion (fun s => range (x s)) ∅)) (fun y hy => mem_iUnion.mpr (hgen y hy))
  intro t ht
  obtain ⟨s,hs⟩ := directedFinite hmono.directed_le t.finite_toSet ht
  exact ⟨x s,hx s,hbase s,hs,subset_iUnion (fun s => range (x s)) s⟩

end Charts

section Union
open Set
variable {J : Type*} [SemilatticeSup J]
  {G : J → Type*} [∀ j, L.Structure (G j)]

/- A directed union of elementary stages is elementary over each stage. For a quantifier move the
parameters and a proposed witness to a common stage. -/
lemma elementaryCover (x : ∀ s, G s ↪[L] M)
    (D : ∀ s t, s ≤ t → G s → G t)
    (hd : ∀ s t (h : s ≤ t), ∃ e : G s ↪ₑ[L] G t, ⇑e = D s t h)
    (hc : ∀ s t (h : s ≤ t), (⇑(x t)) ∘ D s t h = x s)
    (hv : ∀ y : M, ∃ s i, x s i = y)
    {α : Type} {n} (φ : L.BoundedFormula α n) (s : J)
    (v : α → G s) (z : Fin n → G s) :
    φ.Realize (x s ∘ v) (x s ∘ z) ↔ φ.Realize v z := by
  induction φ generalizing s v with
  | falsum => rfl
  | equal l r =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      (x s).injective.eq_iff]
  | rel r ts =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact (x s).map_rel r (fun i => (ts i).realize (Sum.elim v z))
  | imp p q hp hq => rw [BoundedFormula.realize_imp,BoundedFormula.realize_imp,hp,hq]
  | all p ih =>
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    constructor
    · intro h i
      apply (ih s v (Fin.snoc z i)).mp
      rw [Fin.comp_snoc]
      exact h _
    intro h y
    obtain ⟨t,j,rfl⟩ := hv y
    let u := s ⊔ t
    have hsu : s ≤ u := le_sup_left
    have htu : t ≤ u := le_sup_right
    obtain ⟨f,hf⟩ := hd s u hsu
    have hs : ⇑(x u) ∘ f = x s := by rw [hf,hc s u hsu]
    have ht : x u (D t u htu j) = x t j := congrFun (hc _ _ htu) j
    have h' := (f.map_boundedFormula (.all p) v z).mpr
      (BoundedFormula.realize_all.mpr h)
    have q := BoundedFormula.realize_all.mp h' (D t u htu j)
    have y' := (ih u (f ∘ v) (Fin.snoc (f ∘ z) (D t u htu j))).mpr q
    simp only [Fin.comp_snoc, ← Function.comp_assoc, hs, ht] at y'
    exact y'

/- A finite tuple lies in one stage. The universal closure of each isolating implication then
passes to the entire model. -/
lemma atomicCover [Nonempty J] (x : ∀ s, G s ↪ₑ[L] M)
    (hc : Monotone fun s => range (x s))
    (hv : ∀ y : M, ∃ s i, x s i = y)
    (ha : ∀ s (n : ℕ) (v : Fin n → G s), ∃ φ : L.Formula (Fin n), φ.Realize v ∧
      ∀ ψ : L.Formula (Fin n), ψ.Realize v → ∀ z : Fin n → G s, φ.Realize z → ψ.Realize z) :
    IsAtomicModel L M := by
  intro n v
  obtain ⟨s,h⟩ := directedFinite hc.directed_le (finite_range v) (by
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr (hv _))
  obtain ⟨t,rfl⟩ := range_subset_range_iff_exists_comp.mp h
  obtain ⟨φ,hφ,hiso⟩ := ha s n t
  refine ⟨φ,((x s).map_formula φ t).mpr hφ,?_⟩
  intro ψ hψ z hz
  let p : L.Formula Empty := Formula.iAlls (Fin n)
    ((φ.imp ψ).relabel (Sum.inr : Fin n → Empty ⊕ Fin n))
  have hp : G s ⊨ p := by
    apply Formula.realize_iAlls.mpr
    intro a
    apply Formula.realize_relabel.mpr
    exact Formula.realize_imp.mpr (hiso ψ (((x s).map_formula ψ t).mp hψ) a)
  have hq : M ⊨ p := ((x s).map_sentence p).mp hp
  exact (Formula.realize_imp.mp (Formula.realize_relabel.mp
    (Formula.realize_iAlls.mp hq z))) hz

lemma chartCard {α : Type w} (x : Finset α → ℕ → M)
    (hv : ∀ y : M, ∃ s i, x s i = y) :
    #M ≤ max ℵ₀ #α := by
  let f : Finset α × ℕ → M := fun p => x p.1 p.2
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨s,i,h⟩ := hv y
    exact ⟨(s,i),h⟩
  apply (mk_le_of_surjective hf).trans
  cases finite_or_infinite α with
  | inl h => exact (mk_le_aleph0_iff.mpr (by infer_instance)).trans (le_max_left _ _)
  | inr h =>
    rw [mk_prod, mk_finset_of_infinite, lift_uzero, mk_nat, lift_aleph0, mul_aleph0_eq
      (aleph0_le_mk_iff.mpr h)]
    exact le_max_right _ _

variable {I : Type w} [LinearOrder I] [L.Structure ℕ]

lemma makeLimit (D : Finset I → Finset I → ℕ → ℕ)
    (hd : ∀ s t, s ⊆ t → ∃ e : ℕ ↪ₑ[L] ℕ, ⇑e = D s t)
    (hid : ∀ s, D s s = id)
    (hcomp : ∀ s t u, s ⊆ t → t ⊆ u → D t u ∘ D s t = D s u) :
    ∃ (X : Type w) (_ : L.Structure X) (x : Finset I → ℕ ↪ₑ[L] X),
      (∀ s t, s ⊆ t → (⇑(x t)) ∘ D s t = x s) ∧ (∀ y : X, ∃ s i, x s i = y) ∧
      ∀ (Y : Type w) [L.Structure Y] (z : Finset I → ℕ ↪ₑ[L] Y),
        (∀ s t, s ⊆ t → (⇑(z t)) ∘ D s t = z s) →
        (∀ y : Y, ∃ s i, z s i = y) → Nonempty (X ≃[L] Y) := by
  classical
  let G := fun _ : Finset I => ℕ
  choose e he using (fun s t h => hd s t h)
  let f := fun (s t : Finset I) (h : s ≤ t) => (e s t h).toEmbedding
  have ef (s t : Finset I) (h : s ≤ t) : ⇑(f s t h) = D s t := he s t h
  have ds : DirectedSystem G (fun {i j} h => ⇑(f i j h)) := by
    constructor
    · intro i n
      rw [ef,hid]; rfl
    intro k j i hij hjk n
    rw [ef, ef, ef]
    exact congrFun (hcomp _ _ _ hij hjk) n
  let X := FirstOrder.Language.DirectLimit G f
  let u (s) : ℕ ↪[L] X := FirstOrder.Language.DirectLimit.of L _ G f s
  have hu (s t) (h : s ⊆ t) : ⇑(u t) ∘ D s t = u s := by
    rw [← ef s t h]
    funext i
    exact FirstOrder.Language.DirectLimit.of_f (f := f) (hij := h) (x := i)
  have hv (y : X) : ∃ s i, u s i = y := FirstOrder.Language.DirectLimit.exists_of y
  let x (s) : ℕ ↪ₑ[L] X := ⟨u s, by
    intro n φ v
    have h := elementaryCover (G := G) u (fun i j _ => D i j) hd hu hv (n := 0) φ s v default
    rw [Unique.eq_default (u s ∘ (default : Fin 0 → ℕ))] at h
    rw [Unique.eq_default (default : Fin 0 → ℕ)] at h
    exact h⟩
  refine ⟨X,inferInstance,x,hu,hv,?_⟩
  intro Y _ z hz hy
  let t (s) := (z s).toEmbedding
  have ht (i j) (h : i ≤ j) (n) : t j (f i j h n) = t i n := by
    rw [ef]; exact congrFun (hz i j h) n
  let l := FirstOrder.Language.DirectLimit.lift L _ G f t ht
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨s,i,rfl⟩ := hy y
    exact ⟨u s i, FirstOrder.Language.DirectLimit.lift_of t ht i⟩
  exact ⟨⟨Equiv.ofBijective l ⟨l.injective,hl⟩, fun {_} a b => l.map_fun a b,
    fun {_} a b => l.map_rel a b⟩⟩

end Union

/- Unconditional existence at the first limit. Consecutive models admit elementary embeddings by
downward Loewenheim-Skolem and uniqueness at the smaller size. -/
lemma firstLimit (hL : L.card ≤ ℵ₀)
    (h : ∀ n : ℕ, AtomicCategorical T (ℵ_ n)) :
    ∃ (M : Type w) (_ : L.Structure M), M ⊨ T ∧ IsAtomicModel L M ∧ #M = ℵ_ Ordinal.omega0 := by
  classical
  choose G S t a c using fun n => (h n).1
  have step (n : ℕ) : Nonempty (G n ↪ₑ[L] G (n+1)) := by
    have h0 : ℵ₀ ≤ ℵ_ (n : Ordinal.{w}) := aleph0_le_aleph _
    have hle : ℵ_ (n : Ordinal.{w}) ≤ #(G (n+1)) := by
      rw [c,aleph_le_aleph]
      exact_mod_cast Nat.le_succ n
    obtain ⟨A,_,hA⟩ := L.exists_elementarySubstructure_card_eq (M := G (n+1)) ∅ _ h0
      (by simp) (by simpa using hL.trans h0) (by simpa using hle)
    obtain ⟨u⟩ := (h n).2 (G n) A (t n) ((A.subtype.theory_model_iff T).mpr (t _))
      (a n) (atomBelow A.subtype (a _)) (c n) (by simpa using hA)
    exact ⟨A.subtype.comp u.toElementaryEmbedding⟩
  let e (n) := (step n).some
  let f (n) := (e n).toEmbedding
  let D := DirectedSystem.natLERec f
  have hD (i j : ℕ) (hij : i ≤ j) : ∃ z : G i ↪ₑ[L] G j, ⇑z = D i j hij := by
    induction j, hij using Nat.le_induction with
    | base =>
      refine ⟨ElementaryEmbedding.refl _ _,?_⟩
      simp only [D, DirectedSystem.coe_natLERec, Nat.leRecOn_self]
      rfl
    | succ j hij ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(e j).comp z,?_⟩
      funext m
      change e j (z m) = D i (j+1) _ m
      rw [hz]
      simp only [D,DirectedSystem.coe_natLERec, Nat.leRecOn_succ hij]
      rfl
  let X := FirstOrder.Language.DirectLimit G D
  let u (i) : G i ↪[L] X := FirstOrder.Language.DirectLimit.of L ℕ G D i
  have hu (i j) (hij : i ≤ j) : ⇑(u j) ∘ D i j hij = u i := by
    funext m
    exact FirstOrder.Language.DirectLimit.of_f (f := D) (hij := hij) (x := m)
  have hv (y : X) : ∃ s i, u s i = y := FirstOrder.Language.DirectLimit.exists_of y
  let x (i) : G i ↪ₑ[L] X := ⟨u i,by
    intro n φ v
    have he := elementaryCover (G := G) u (fun i j h => ⇑(D i j h)) hD hu hv (n := 0) φ i v default
    rw [Unique.eq_default (u i ∘ (default : Fin 0 → G i))] at he
    exact he⟩
  have ax : IsAtomicModel L X := atomicCover (G := G) x
    (fun i j hij => Set.range_subset_range_iff_exists_comp.mpr ⟨D i j hij,(hu i j hij).symm⟩)
    hv a
  have lower (n : ℕ) : ℵ_ (n : Ordinal.{w}) ≤ #X :=
    (c n).symm.le.trans (mk_le_of_injective (u n).injective)
  have hω : ℵ_ Ordinal.omega0 ≤ #X := by
    obtain ⟨o,ho⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans (lower 0))
    rw [← ho,aleph_le_aleph]
    by_contra! hn
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hn
    have h' := lower (n+1)
    rw [← ho,aleph_le_aleph] at h'
    exact (not_le.mpr (by exact_mod_cast Nat.lt_succ_self n)) h'
  have hn := aleph0_le_aleph (Ordinal.omega0.{w})
  obtain ⟨A,_,hA⟩ := L.exists_elementarySubstructure_card_eq (M := X) ∅ _ hn
    (by simp) (by simpa using hL.trans hn) (by simpa using hω)
  exact ⟨A,inferInstance,(A.subtype.theory_model_iff T).mpr
    (((x 0).theory_model_iff T).mp (t 0)),atomBelow A.subtype ax,by simpa using hA⟩

lemma properPair [L.Structure ℕ] (hL : L.card ≤ ℵ₀)
    (h0 : AtomicCategorical T ℵ₀)
    {A : Type w} [L.Structure A] (t : A ⊨ T) (a : IsAtomicModel L A)
    (c : #A = ℵ₀) (e : A ≃[L] ℕ)
    {X : Type w} [L.Structure X] (tx : X ⊨ T) (ax : IsAtomicModel L X)
    (cx : #X = ℵ_ Ordinal.omega0) :
    ∃ (f : ℕ ↪ₑ[L] ℕ) (p : ℕ), p ∉ Set.range f := by
  have big : ℵ₀ < #X := by
    rw [cx, ← aleph_zero,aleph_lt_aleph]
    exact Ordinal.omega0_pos
  obtain ⟨Y,_,cy⟩ := cutDown hL ∅ Set.countable_empty big.le
  have hy : ¬ Function.Surjective Y.subtype :=
    fun hs => big.not_ge ((mk_le_of_surjective hs).trans cy.le)
  obtain ⟨p,hp⟩ := not_forall.mp hy
  have : Countable ↥Y := mk_le_aleph0_iff.mp cy.le
  obtain ⟨Z,hz,cz⟩ := cutDown hL (insert p (Set.range Y.subtype))
    ((Set.countable_range Y.subtype).insert p) big.le
  obtain ⟨y⟩ := h0.2 A Y t ((Y.subtype.theory_model_iff _).mpr tx) a
    (atomBelow Y.subtype ax) c cy
  obtain ⟨z⟩ := h0.2 A Z t ((Z.subtype.theory_model_iff _).mpr tx) a
    (atomBelow Z.subtype ax) c cz
  let i : Y → Z := fun v => ⟨Y.subtype v,hz (Set.mem_insert_of_mem _ ⟨v,rfl⟩)⟩
  let j : Y ↪ₑ[L] Z := ⟨i,by
    intro n φ v
    exact (Z.subtype.map_formula _ _).symm.trans (Y.subtype.map_formula _ _)⟩
  let u := e.comp z.symm
  let v := y.comp e.symm
  let q : Z := ⟨p,hz (Set.mem_insert _ _)⟩
  refine ⟨u.toElementaryEmbedding.comp (j.comp v.toElementaryEmbedding), u q,?_⟩
  rintro ⟨n,hp'⟩
  exact hp ⟨v n, congrArg Subtype.val (u.injective hp')⟩

section Reconstruction
open Set
variable {X : Type w} {C : Set (ℕ → X)} {E : Set (ℕ → ℕ)}
  {d : Finset ℕ → Finset ℕ → ℕ → ℕ} {a : ℕ}
  {I : Type w} [LinearOrder I]

lemma onBasis (hfill : ∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → X) (u : ℕ → X), u ∈ C →
      (∀ t, t ⊂ s → x t ∈ C ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ C, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t)
    {b : ℕ → X} {B : Set X} (hb : b ∈ C) (hB : ∀ (s : Finset ℕ) (x : ℕ → X), InjOn x ↑s → (∀ i ∈ s, x i ∈ B) →
        ∃ u ∈ C, u ∘ d ∅ s = b ∧ ∀ i ∈ s, u (d {i} s a) = x i)
    (hspan : ∀ P : Set X, range b ⊆ P → B ⊆ P →
        (∀ t : Finset X, ↑t ⊆ P → ∃ f ∈ C, range b ⊆ range f ∧ ↑t ⊆ range f ∧ range f ⊆ P) →
        P = Set.univ)
    (v : I ≃ B) (D : Finset I → Finset I → ℕ → ℕ)
    (hid : ∀ s, d s s = id) (hD : ∀ s : Finset I, ∃ f : I → ℕ, InjOn f ↑s ∧
      ∀ r t, r ⊆ t → t ⊆ s → D r t = d (r.image f) (t.image f)) :
    ∃ x : Finset I → ℕ → X, (∀ s, x s ∈ C) ∧ (∀ r s, r ⊆ s → x s ∘ D r s = x r) ∧
      ∀ y, ∃ s i, x s i = y := by
  classical
  have hdi (s) : D s s = id := by
    obtain ⟨f,_,hf⟩ := hD s
    rw [hf _ _ Subset.rfl Subset.rfl,hid]
  cases isEmpty_or_nonempty I with
  | inl h =>
    have h0 (s : Finset I) : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i => isEmptyElim i)
    have he := hspan (range b) Subset.rfl (by
      intro y hy
      exact isEmptyElim (v.symm ⟨y,hy⟩)) (fun t ht => ⟨b,hb,Subset.rfl,ht,Subset.rfl⟩)
    exact ⟨fun _ => b,fun _ => hb,fun r s _ => by rw [h0 r,h0 s,hdi]; rfl,
      fun y => ⟨∅,show y ∈ range b from he.symm ▸ mem_univ y⟩⟩
  | inr h =>
    obtain ⟨x,hx,hr⟩ := assembledCharts hfill hB (fun i => (v i).val)
      (Subtype.val_injective.comp v.injective) (range_subset_iff.mpr fun i => (v i).prop)
      D hdi hD
    have hsurj : (⋃ s, range (x s)) = Set.univ := covered hspan (fun s => (hx s).1)
      (fun s => range_subset_range_iff_exists_comp.mpr ⟨_,(hx s).2.1.symm⟩)
      (fun r s h => range_subset_range_iff_exists_comp.mpr ⟨_,(hr r s h).symm⟩) (by
        intro y hy
        obtain ⟨i,hi⟩ := v.surjective ⟨y,hy⟩
        exact ⟨{i},_,((hx {i}).2.2 i (by simp)).trans (congrArg Subtype.val hi)⟩)
    exact ⟨x,fun s => (hx s).1,hr,fun y => mem_iUnion.mp (hsurj.symm ▸ mem_univ y)⟩

/- The spanning property forces the basis to have the size of the uncountable model. Rebuild on
any linear order of this size, with no regularity assumption. -/
lemma present (hin : ∀ c ∈ C, Function.Injective c)
    (hcomp : ∀ c ∈ C, ∀ e, c ∘ e ∈ C ↔ e ∈ E)
    (hcov : ∀ S : Set X, S.Countable → ∃ c ∈ C, S ⊆ range c)
    (hX : ℵ₀ < #X) (hI : #I = #X)
    (hid : ∀ s, d s s = id) (hr : ∀ (s t : Finset ℕ) (r : ℕ → ℕ), s ⊆ t →
    StrictMonoOn r t → d (s.image r) (t.image r) = d s t)
    (hfresh :     (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ d ∅ {0} = f ∘ d ∅ s →
      ∀ v ∈ E, Set.range (f ∘ d ∅ s) ⊆ Set.range v → (∀ j ∈ s, f (d {j} s a) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ d ∅ (insert i s) = f ∘ d ∅ s ∧
        g (d {i} (insert i s) a) = c a ∧ ∀ j ∈ s, g (d {j} (insert i s) a) = f (d {j} s a)))
    (hnew :     (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : Finset ℕ, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ d ∅ {0} = b₀ ∧ c a ∈ V ∧ c a ∉ U))
    (hfill : ∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → ℕ) (u : ℕ → ℕ), u ∈ E →
      (∀ t, t ⊂ s → x t ∈ E ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ E, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t)
    (D : Finset I → Finset I → ℕ → ℕ)
    (hD : ∀ s : Finset I, ∃ f : I → ℕ, InjOn f ↑s ∧
      ∀ r t, r ⊆ t → t ⊆ s → D r t = d (r.image f) (t.image f)) :
    ∃ x : Finset I → ℕ → X, (∀ s, x s ∈ C) ∧ (∀ r s, r ⊆ s → x s ∘ D r s = x r) ∧
      ∀ y, ∃ s i, x s i = y := by
  obtain ⟨b,hb,_⟩ := hcov ∅ countable_empty
  obtain ⟨B,hB,hs⟩ := spanning hin hcomp hcov hb hid hfresh hnew
  have fill := fillCharts hin hcomp hcov hfill
  obtain ⟨D',hD'⟩ := spread (I := (#B).ord.ToType) hr
  obtain ⟨v⟩ := Cardinal.eq.mp (mk_ord_toType #B)
  obtain ⟨x,_,_,hv⟩ := onBasis fill hb hB hs v D' hid hD'
  have h := chartCard x hv
  rw [mk_ord_toType] at h
  have he : #X = #B := le_antisymm ((le_max_iff.mp h).resolve_left (not_le.mpr hX)) (mk_set_le _)
  obtain ⟨u⟩ := Cardinal.eq.mp (hI.trans he)
  exact onBasis fill hb hB hs u D hid hD

end Reconstruction

lemma shiftComplete (s : L ≃ᴸ K) (ht : T.IsComplete)
    [K.Structure ℕ] (t : ℕ ⊨ s.toLHom.onTheory T) :
    (s.toLHom.onTheory T).IsComplete := by
  refine ⟨⟨Theory.ModelType.of _ ℕ⟩,?_⟩
  intro ψ
  obtain ⟨φ,rfl⟩ : ∃ φ : L.Sentence, s.toLHom.onSentence φ = ψ :=
    (s.onBoundedFormula (α := Empty) (n := 0)).surjective ψ
  have h (Y : (s.toLHom.onTheory T).ModelType.{0,0,0}) :
      Y ⊨ s.toLHom.onSentence φ ↔ T ⊨ᵇ φ := by
    let : L.Structure Y := s.toLHom.reduct Y
    have : Y ⊨ T := (s.toLHom.onTheory_model _).mp Y.is_model
    exact (s.toLHom.realize_onSentence Y φ).trans (ht.realize_sentence_iff φ Y)
  by_cases hφ : T ⊨ᵇ φ
  · exact Or.inl (Theory.models_sentence_iff.mpr fun Y => (h Y).mpr hφ)
  exact Or.inr (Theory.models_sentence_iff.mpr fun Y =>
    Formula.realize_not.mpr fun hy => hφ ((h Y).mp hy))

lemma chartsFromTheory [L.Structure ℕ]
    (hL : L.card ≤ ℵ₀) (h0 : AtomicCategorical T ℵ₀)
    (t : M ⊨ T) (a : IsAtomicModel L M) (c : #M = ℵ₀) (e : M ≃[L] ℕ)
    (u : N ⊨ T) (b : IsAtomicModel L N) (k : ℵ₀ ≤ #N) :
    ∀ S : Set N, S.Countable → ∃ z : ℕ ↪ₑ[L] N, S ⊆ Set.range z := by
  intro S hs
  obtain ⟨W,hw,hwc⟩ := cutDown hL S hs k
  obtain ⟨i⟩ := h0.2 M W t ((W.subtype.theory_model_iff T).mpr u) a (atomBelow W.subtype b) c hwc
  let j := i.comp e.symm
  refine ⟨W.subtype.comp j.toElementaryEmbedding,?_⟩
  intro y hy
  obtain ⟨m,hm⟩ := j.surjective (⟨y,hw hy⟩ : W)
  exact ⟨m,congrArg Subtype.val hm⟩

lemma chartComp [L.Structure ℕ] (x : ℕ ↪ₑ[L] M) (f : ℕ → ℕ) :
    (∃ y : ℕ ↪ₑ[L] M, ⇑y = x ∘ f) ↔ ∃ u : ℕ ↪ₑ[L] ℕ, ⇑u = f := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨⟨f,?_⟩,rfl⟩
    intro n φ v
    have h := y.map_formula φ v
    rw [hy, Function.comp_assoc, x.map_formula] at h
    exact h
  rintro ⟨u,rfl⟩
  exact ⟨x.comp u,rfl⟩

lemma sameCharts [K.Structure ℕ] (s : L ≃ᴸ K) :
    let _ := s.toLHom.reduct ℕ
    {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f} =
      {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[L] ℕ, ⇑u = f} := by
  let _ := s.toLHom.reduct ℕ
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨u,fun {_} φ v => (s.toLHom.realize_onFormula φ).symm.trans
      ((u.map_formula _ v).trans (s.toLHom.realize_onFormula φ))⟩,rfl⟩
  rintro ⟨u,rfl⟩
  refine ⟨⟨u,?_⟩,rfl⟩
  intro n ψ v
  obtain ⟨φ,rfl⟩ := ontoFormula s n ψ
  exact (s.toLHom.realize_onFormula φ).trans
    ((u.map_formula _ v).trans (s.toLHom.realize_onFormula φ).symm)

/- Diagonalize finite approximations. At stage n reserve enough boundary values to fix the first
n outputs forever. The pointwise limit preserves every finite tuple. -/
lemma closeFaces {K : FirstOrder.Language.{0,0}} [K.Structure ℕ]
    (E : Set (ℕ → ℕ)) (he : E = {f | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f})
    (s : Finset ℕ) (d : Finset ℕ → Finset ℕ → ℕ → ℕ) (x : Finset ℕ → ℕ → ℕ)
    (approx : ∀ n : ℕ, ∃ g ∈ E, ∀ t, t ⊂ s → ∀ i < n, g (d t s i) = x t i)
    (iso : ∀ n : ℕ, ∃ m : ℕ, ∀ u ∈ E, ∀ v ∈ E,
      (∀ t, t ⊂ s → ∀ i < m, u (d t s i) = v (d t s i)) →
      ∀ k : ℕ, ∃ w ∈ E, (∀ i < n, w i = u i) ∧
        ∀ t, t ⊂ s → ∀ i < k, w (d t s i) = v (d t s i)) :
    ∃ g ∈ E, ∀ t, t ⊂ s → g ∘ d t s = x t := by
  classical
  choose m hm using iso
  let nbd (n : ℕ) := max n (m n)
  let Q (n : ℕ) (f : ℕ → ℕ) := f ∈ E ∧
    ∀ t, t ⊂ s → ∀ i < nbd n, f (d t s i) = x t i
  have step (n : ℕ) (u : {f // Q n f}) :
      ∃ w : {f // Q (n+1) f}, ∀ i < n, w.val i = u.val i := by
    obtain ⟨v,hv,hv'⟩ := approx (max (m n) (nbd (n+1)))
    obtain ⟨w,hw,hwu,hwv⟩ := hm n u u.prop.1 v hv (by
      intro t ht i hi
      rw [u.prop.2 t ht i (lt_max_of_lt_right hi),hv' t ht i (lt_max_of_lt_left hi)]) (nbd (n+1))
    exact ⟨⟨w,hw,fun t ht i hi => (hwv t ht i hi).trans
      (hv' t ht i (lt_max_of_lt_right hi))⟩, hwu⟩
  obtain ⟨g₀,h₀⟩ := approx (nbd 0)
  let z : ∀ n, {f // Q n f} := Nat.rec (motive := fun n => {f // Q n f}) ⟨g₀,h₀⟩
    (fun n u => (step n u).choose)
  have eq (i n : ℕ) (h : i < n) : (z n).val i = (z (i+1)).val i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ((step n (z n)).choose_spec i h).trans ih
  let g : ℕ → ℕ := fun i => (z (i+1)).val i
  have ge : g ∈ E := by
    rw [he]
    refine ⟨⟨g,?_⟩,rfl⟩
    intro l φ a
    obtain ⟨N,hN⟩ := Finite.bddAbove_range a
    have hq := (z (N+1)).prop.1
    rw [he] at hq
    obtain ⟨f,hf⟩ := hq
    have ha : ⇑f ∘ a = g ∘ a := by
      rw [hf]
      funext j
      exact eq (a j) (N+1) (Nat.lt_succ_of_le (hN ⟨j,rfl⟩))
    rw [← ha,f.map_formula]
  refine ⟨g,ge,?_⟩
  intro t ht
  funext i
  let n := max i (d t s i) + 1
  exact (eq (d t s i) n (Nat.lt_succ_of_le (le_max_right _ _))).symm.trans
    ((z n).prop.2 t ht i (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (le_max_left _ _)))

/- On the empty and singleton supports the prescribed witness already extends the boundary.
Higher dimensions use approximation and stabilization. -/
lemma localData (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) [K.Structure ℕ]
    (U : K.Theory) (hK : K.card ≤ ℵ₀) (ht : U.IsComplete) (t : ℕ ⊨ U) (a : IsAtomicModel K ℕ)
    (h : ∀ n : ℕ, AtomicCategorical U (ℵ_ n)) :
    let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[K] ℕ, ⇑u = f}
    ∃ (d : Finset ℕ → Finset ℕ → ℕ → ℕ) (a : ℕ),
    (∀ s t, s ⊆ t → d s t ∈ E) ∧
    (∀ s, d s s = id) ∧
    (∀ s t u, s ⊆ t → t ⊆ u → d t u ∘ d s t = d s u) ∧
    (∀ (s t : Finset ℕ) (r : ℕ → ℕ), s ⊆ t →
    StrictMonoOn r t → d (s.image r) (t.image r) = d s t) ∧ (∀ s, Set.InjOn (fun i => d {i} s a) ↑s) ∧
    (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ d ∅ {0} = f ∘ d ∅ s →
      ∀ v ∈ E, Set.range (f ∘ d ∅ s) ⊆ Set.range v → (∀ j ∈ s, f (d {j} s a) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ d ∅ (insert i s) = f ∘ d ∅ s ∧
        g (d {i} (insert i s) a) = c a ∧ ∀ j ∈ s, g (d {j} (insert i s) a) = f (d {j} s a)) ∧
    (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : Finset ℕ, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ d ∅ {0} = b₀ ∧ c a ∈ V ∧ c a ∉ U) ∧
    (∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → ℕ) (u : ℕ → ℕ), u ∈ E →
      (∀ t, t ⊂ s → x t ∈ E ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ E, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t) := by
  obtain ⟨X,_,tx,ax,cx⟩ := firstLimit hK h
  have h0 : AtomicCategorical U ℵ₀ := by simpa using h 0
  have pp := properPair hK h0 t a mk_nat (Language.Equiv.refl _ _) tx ax cx
  obtain ⟨e,p,hpair⟩ := h1 K U hK ht t a h ⟨X,inferInstance,tx,ax,cx⟩ pp
  obtain ⟨d,hde,hd⟩ := h2 K U hK ht t a h e p hpair
  subst e
  have happrox := h3 K U hK ht t a h d p hpair.2.2.2.1 hd
  have hiso := h4 K U hK ht t a h d p hpair.2.2.2.1 hd
  obtain ⟨he,hi,hc,hr,_,hj,_,hf⟩ := hd
  refine ⟨d,p,he,hi,hc,hr,hj,hf,hpair.2.2.2.2,?_⟩
  intro s x u hu hx hxt
  by_cases hs : 2 ≤ s.card
  · obtain ⟨g,hg,hgt⟩ := closeFaces (K := K) _ rfl s d x
      (happrox s hs x u hu hx hxt) (hiso s hs)
    have hb : (∅ : Finset ℕ) ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,by
        intro hzero
        rw [← hzero,Finset.card_empty] at hs
        omega⟩
    refine ⟨g,hg,?_,?_,hgt⟩
    · have h0 := (hx ∅ hb).2.1
      rw [hi,Function.comp_id] at h0
      exact (hgt _ hb).trans h0
    intro i hmem
    have hlt : ({i} : Finset ℕ) ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hmem,by
        intro hsing
        rw [← hsing, Finset.card_singleton] at hs
        omega⟩
    exact (congrFun (hgt _ hlt) p).trans (by
      have hpt := (hx _ hlt).2.2 i (by simp)
      rw [hi] at hpt
      exact hpt)
  refine ⟨u,hu,rfl,fun _ _ => rfl,?_⟩
  intro r hr
  have hlt := Finset.card_lt_card hr
  have hr0 : r = ∅ := Finset.card_eq_zero.mp (by omega)
  subst r
  have hb := (hx ∅ hr).2.1
  rw [hi, Function.comp_id] at hb
  exact hb.symm

open Set

lemma fullSize {I : Type w} [LinearOrder I] [L.Structure ℕ]
    {d : Finset ℕ → Finset ℕ → ℕ → ℕ} {a : ℕ} (hinj : ∀ s, InjOn (fun i => d {i} s a) ↑s)
    {D : Finset I → Finset I → ℕ → ℕ}
    (hD : ∀ s : Finset I, ∃ f : I → ℕ, InjOn f ↑s ∧
      ∀ r t, r ⊆ t → t ⊆ s → D r t = d (r.image f) (t.image f))
    (x : Finset I → ℕ ↪ₑ[L] M)
    (hx : ∀ s t, s ⊆ t → (⇑(x t)) ∘ D s t = x s) : #I ≤ #M := by
  apply mk_le_of_injective (f := fun i => x {i} a)
  intro i j h
  let s : Finset I := {i,j}
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s := by simp [s]
  obtain ⟨f,hf,hd⟩ := hD s
  have h' : D {i} s a = D {j} s a := (x s).injective <| calc
    x s (D {i} s a) = x {i} a := congrFun (hx _ _ (Finset.singleton_subset_iff.mpr hi)) _
    _ = x {j} a := h
    _ = x s (D {j} s a) := (congrFun (hx _ _ (Finset.singleton_subset_iff.mpr hj)) _).symm
  rw [hd _ _ (Finset.singleton_subset_iff.mpr hi) Subset.rfl,
      hd _ _ (Finset.singleton_subset_iff.mpr hj) Subset.rfl,
      Finset.image_singleton,Finset.image_singleton] at h'
  exact hf hi hj (hinj _ (Finset.mem_image_of_mem f hi) (Finset.mem_image_of_mem f hj) h')

/- The same system gives an atomic direct limit of the requested size and a presentation of every
other model of that size. -/
lemma transfer [L.Structure ℕ] (hL : L.card ≤ ℵ₀) (h0 : AtomicCategorical T ℵ₀)
    (t : M ⊨ T) (a : IsAtomicModel L M) (c : #M = ℵ₀) (e : M ≃[L] ℕ)
    (hloc : let E := {f : ℕ → ℕ | ∃ u : ℕ ↪ₑ[L] ℕ, ⇑u = f}
      ∃ (d : Finset ℕ → Finset ℕ → ℕ → ℕ) (a : ℕ),
    (∀ s t, s ⊆ t → d s t ∈ E) ∧
    (∀ s, d s s = id) ∧
    (∀ s t u, s ⊆ t → t ⊆ u → d t u ∘ d s t = d s u) ∧
    (∀ (s t : Finset ℕ) (r : ℕ → ℕ), s ⊆ t →
    StrictMonoOn r t → d (s.image r) (t.image r) = d s t) ∧ (∀ s, Set.InjOn (fun i => d {i} s a) ↑s) ∧
    (∀ s i, i ∉ s → ∀ f ∈ E, ∀ c ∈ E, c ∘ d ∅ {0} = f ∘ d ∅ s →
      ∀ v ∈ E, Set.range (f ∘ d ∅ s) ⊆ Set.range v → (∀ j ∈ s, f (d {j} s a) ∈ Set.range v) →
      c a ∉ Set.range v → ∃ g ∈ E, g ∘ d ∅ (insert i s) = f ∘ d ∅ s ∧
        g (d {i} (insert i s) a) = c a ∧ ∀ j ∈ s, g (d {j} (insert i s) a) = f (d {j} s a)) ∧
    (∀ b₀ ∈ E, ∀ U V : Set ℕ, Set.range b₀ ⊆ U → U ⊂ V →
      (∀ A ∈ ({U,V} : Set (Set ℕ)), ∀ t : Finset ℕ, ↑t ⊆ A →
        ∃ f ∈ E, ↑t ⊆ Set.range f ∧ Set.range f ⊆ A) →
      ∃ c ∈ E, c ∘ d ∅ {0} = b₀ ∧ c a ∈ V ∧ c a ∉ U) ∧
    (∀ (s : Finset ℕ) (x : Finset ℕ → ℕ → ℕ) (u : ℕ → ℕ), u ∈ E →
      (∀ t, t ⊂ s → x t ∈ E ∧ x t ∘ d ∅ t = u ∘ d ∅ s ∧
        (∀ i ∈ t, x t (d {i} t a) = u (d {i} s a))) →
      (∀ r t, r ⊆ t → t ⊂ s → x t ∘ d r t = x r) →
      ∃ g ∈ E, g ∘ d ∅ s = u ∘ d ∅ s ∧ (∀ i ∈ s, g (d {i} s a) = u (d {i} s a)) ∧
        ∀ t, t ⊂ s → g ∘ d t s = x t)) (κ : Cardinal.{w}) (hk : ℵ₀ < κ) : AtomicCategorical T κ := by
  classical
  obtain ⟨d,p,he,hi,hc,hr,hj,hf,hn,hh⟩ := hloc
  let I := κ.ord.ToType
  have hI : #I = κ := mk_ord_toType κ
  obtain ⟨D,hD⟩ := spread (I := I) hr
  have hd (s u) (h : s ⊆ u) : ∃ e : ℕ ↪ₑ[L] ℕ, ⇑e = D s u := by
    obtain ⟨f,_,r⟩ := hD u
    rw [r s u h Subset.rfl]
    exact he _ _ (Finset.image_subset_image h)
  have hdi (s) : D s s = id := by
    obtain ⟨f,_,r⟩ := hD s
    rw [r _ _ Subset.rfl Subset.rfl,hi]
  have hdc (s t u) (st : s ⊆ t) (tu : t ⊆ u) : D t u ∘ D s t = D s u := by
    obtain ⟨f,_,r⟩ := hD u
    rw [r t u tu Subset.rfl,r s t st tu,r s u (st.trans tu) Subset.rfl]
    exact hc _ _ _ (Finset.image_subset_image st) (Finset.image_subset_image tu)
  obtain ⟨X,_,x,hx,hv,univX⟩ := makeLimit D hd hdi hdc
  have hxk : #X = κ := by
    refine le_antisymm ((chartCard (fun s => ⇑(x s)) hv).trans ?_) ?_
    · rw [hI,max_eq_right hk.le]
    exact hI ▸ fullSize hj hD x hx
  have xt : X ⊨ T := ((x ∅).theory_model_iff T).mp ((e.toElementaryEmbedding.theory_model_iff T).mp t)
  have xa : IsAtomicModel L X := by
    refine atomicCover (G := fun _ : Finset I => ℕ) x (fun r s h => range_subset_range_iff_exists_comp.mpr
      ⟨D r s,(hx r s h).symm⟩) hv ?_
    intro _ n v
    obtain ⟨φ,hφ,hiso⟩ := a n (e.symm ∘ v)
    let r := e.symm.toElementaryEmbedding
    refine ⟨φ,(r.map_formula φ v).mp hφ,?_⟩
    intro ψ hψ z hz
    exact (r.map_formula ψ z).mp (hiso ψ ((r.map_formula ψ v).mpr hψ) _
      ((r.map_formula φ z).mpr hz))
  refine ⟨⟨X,inferInstance,xt,xa,hxk⟩,?_⟩
  have iso (Y : Type w) [L.Structure Y] (u : Y ⊨ T) (b : IsAtomicModel L Y) (hy : #Y = κ) :
      Nonempty (X ≃[L] Y) := by
    let C := {f : ℕ → Y | ∃ z : ℕ ↪ₑ[L] Y, ⇑z = f}
    let E := {f : ℕ → ℕ | ∃ z : ℕ ↪ₑ[L] ℕ, ⇑z = f}
    have ci : ∀ f ∈ C, Function.Injective f := by
      rintro _ ⟨z,rfl⟩
      exact z.injective
    have cc : ∀ f ∈ C, ∀ g, f ∘ g ∈ C ↔ g ∈ E := by
      rintro _ ⟨z,rfl⟩
      exact chartComp z
    have cv (S : Set Y) (hs : S.Countable) : ∃ f ∈ C, S ⊆ range f := by
      obtain ⟨z,hz⟩ := chartsFromTheory hL h0 t a c e u b (hy.symm ▸ hk.le) S hs
      exact ⟨z,⟨z,rfl⟩,hz⟩
    obtain ⟨y,hc',hyD,hys⟩ := present ci cc cv (hy.symm ▸ hk) (hI.trans hy.symm)
      hi hr hf hn hh D hD
    choose z hz using (show ∀ s, ∃ z : ℕ ↪ₑ[L] Y, ⇑z = y s from hc')
    refine univX Y z ?_ ?_
    · intro r s h
      rw [hz,hz,hyD r s h]
    intro j
    obtain ⟨s,i,heq⟩ := hys j
    exact ⟨s,i,by rw [hz]; exact heq⟩
  intro A B _ _ tA tB aA aB cA cB
  obtain ⟨i⟩ := iso A tA aA cA
  obtain ⟨j⟩ := iso B tB aB cB
  exact ⟨j.comp i.symm⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_categorical.main := by
  intro h1 h2 h3 h4 L T hL ht h κ hk
  have h0 : AtomicCategorical T ℵ₀ := by simpa using h 0
  rcases hk.eq_or_lt with heq|hlt
  · exact heq ▸ h0
  obtain ⟨M,_,t,a,c⟩ := h0.1
  obtain ⟨K,hK,⟨s⟩⟩ := recode hL
  obtain ⟨e⟩ : Nonempty (M ≃ ℕ) := lift_mk_eq'.mp (by simp [c])
  obtain ⟨_,u,r⟩ := lowerCopy s e t
  have loc := localData h1 h2 h3 h4 _ hK (shiftComplete s ht u) u ((atomTransfer s e r).mp a)
    (shiftCats s h)
  let _ := s.toLHom.reduct ℕ
  let z : M ↪ₑ[L] ℕ := ⟨e,fun {_} φ v => (s.toLHom.realize_onFormula φ).symm.trans (r φ v)⟩
  let i : M ≃[L] ℕ := ⟨e,fun {_} f v => z.map_fun f v,fun {_} g v => z.map_rel g v⟩
  refine transfer hL h0 t a c i ?_ κ hlt
  rw [← sameCharts s]
  exact loc

end OMA.R_wp_categorical_R1
