import OMAStatements.S_rna_design_stacking_np_hard

-- Reduction rna-design-stacking-np-hard.R1 of Is designing an RNA sequence for a given fold NP-hard in the stacking model?
-- Credit: @0thomas
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_rna_design_stacking_np_hard_R1

/-!
# Reduction to finite obstructions on two cuts

The proof takes the hardness branch. The first step is the general
Cook–Levin transfer for a typed unary encoding of 3-SAT. The second asks
for a uniform representation of 3-SAT by a family of finite cut problems.
It is the open construction in this approach.

For a feasible set A of stack starts outside the target, let N A consist of
the target starts blocked by A. The target wins strictly precisely when
every nonempty compatible A has more blockers than starts. This uses
pairwise consistency of all the unblocked starts, and counts possible new
stacks at joins only as a lower bound. Passing to a smallest violation
leaves just singletons and equal-size exchanges with redundant blocking.

The allowed symbol pairs form a four-vertex path. Represent its two sides
by one bit and its two internal vertices by another. In a witness the
second bit may always be thinned to a minimum vertex cover of the target
matching. Hence the remaining feasibility problem uses only two cuts.
One can discard an exchange before choosing the cuts if its union with
all unblocked starts already requires more arcs than the target has.
-/

open OMA.S_rna_design_stacking_np_hard Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7b65c3c158e386ee493a3429c0543e19c02ea56/reductions/beltway-ring-distances-polynomial-time.R1.H1.R1.lean#L38-L42 (via LTS Wiki)
/-- Reassemble a natural number from its binary digits. -/
lemma undo (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn,List.foldr_cons,ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7b65c3c158e386ee493a3429c0543e19c02ea56/reductions/beltway-ring-distances-polynomial-time.R1.H1.R1.lean#L43-L60 (via LTS Wiki)

/-- A doubled-bit block and its terminator determine both the data and the remaining suffix. -/
lemma frame (a b s t : List Bool)
    (h : (a.flatMap fun i => [i,i]) ++ [true,false] ++ s =
         (b.flatMap fun i => [i,i]) ++ [true,false] ++ t) : a=b ∧ s=t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons j b => cases j <;> simp at h
  | cons i a ih =>
    cases b with
    | nil => cases i <;> simp at h
    | cons j b =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨rfl,_,q⟩ := h
      obtain ⟨rfl,rfl⟩ := ih b q
      exact ⟨rfl,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7b65c3c158e386ee493a3429c0543e19c02ea56/reductions/beltway-ring-distances-polynomial-time.R1.H1.R1.lean#L62-L66 (via LTS Wiki)
/-- The natural number at the start of an encoded string is unambiguous. -/
lemma enc_head {a b : ℕ} {s t : List Bool} (h : encNat a ++ s = encNat b ++ t) :
    a=b ∧ s=t := by
  obtain ⟨e,rfl⟩ := frame a.bits b.bits s t h
  exact ⟨by rw [←undo a,←undo b,e],rfl⟩

lemma enc_nonempty (n : ℕ) (s : List Bool) : encNat n ++ s ≠ [] := by
  simp [encNat]

lemma enc_arcs {s t : List (ℕ × ℕ)}
    (h : (s.flatMap fun p => encNat p.1 ++ encNat p.2) =
         (t.flatMap fun p => encNat p.1 ++ encNat p.2)) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [List.flatMap_cons, List.append_assoc] at h
      exact (enc_nonempty _ _ h.symm).elim
  | cons a s ih =>
    cases t with
    | nil =>
      rw [List.flatMap_cons, List.append_assoc] at h
      exact (enc_nonempty _ _ h).elim
    | cons b t =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hl, hr⟩ := enc_head h
      obtain ⟨he, ht⟩ := enc_head hr
      rw [Prod.ext hl he, ih ht]

lemma enc_unique {a b : ℕ} {s t : List (ℕ × ℕ)}
    (h : encInstance a s = encInstance b t) : a = b ∧ s = t := by
  unfold encInstance at h
  obtain ⟨rfl, e⟩ := enc_head h
  exact ⟨rfl, enc_arcs e⟩

lemma on_valid_input {n : ℕ} {L : List (ℕ × ℕ)}
    (hL : L.Nodup) (hT : IsAdmissible n L.toFinset) :
    RNADesign (encInstance n L) ↔ ∃ w, IsDesign n w L.toFinset := by
  constructor
  · rintro ⟨m, M, e, _, _, h⟩
    obtain ⟨rfl, rfl⟩ := enc_unique e
    exact h
  · exact fun h => ⟨n, L, rfl, hL, hT, h⟩

/- Structure is hereditary and all its constraints involve at most two arcs. -/
variable {n : ℕ} {S T X Y D R : Finset (ℕ × ℕ)} {w : ℕ → Base}

lemma sub_structure (h : IsStructure n T) (hS : S ⊆ T) : IsStructure n S := by
  refine ⟨fun p hp => h.1 p (hS hp), ?_, ?_⟩
  · exact fun p hp q hq => h.2.1 p (hS hp) q (hS hq)
  · exact fun p hp q hq => h.2.2 p (hS hp) q (hS hq)

lemma sub_compatible (h : IsCompatible w T) (hS : S ⊆ T) : IsCompatible w S :=
  fun p hp => h p (hS hp)

lemma structure_of_pairwise
    (h : ∀ p ∈ T, ∀ q ∈ T, ∃ Z, IsStructure n Z ∧ p ∈ Z ∧ q ∈ Z) :
    IsStructure n T := by
  constructor
  · intro p hp
    obtain ⟨_, hz, hz', _⟩ := h p hp p hp
    exact hz.1 p hz'
  constructor
  · intro p hp q hq
    obtain ⟨_, hz, hz', hz''⟩ := h p hp q hq
    exact hz.2.1 p hz' q hz''
  · intro p hp q hq
    obtain ⟨_, hz, hz', hz''⟩ := h p hp q hq
    exact hz.2.2 p hz' q hz''

lemma union_structure (hx : IsStructure n X) (hy : IsStructure n Y)
    (h : ∀ p ∈ Y, ∃ Z, IsStructure n Z ∧ X ⊆ Z ∧ p ∈ Z) :
    IsStructure n (X ∪ Y) := by
  apply structure_of_pairwise
  intro p hp q hq
  rcases mem_union.mp hp with xp | yp <;> rcases mem_union.mp hq with xq | yq
  · exact ⟨X, hx, xp, xq⟩
  · obtain ⟨Z, hz, hsub, hq'⟩ := h q yq
    exact ⟨Z, hz, hsub xp, hq'⟩
  · obtain ⟨Z, hz, hsub, hp'⟩ := h p yp
    exact ⟨Z, hz, hp', hsub xq⟩
  · exact ⟨Y, hy, yp, yq⟩

lemma union_compatible (hx : IsCompatible w X) (hy : IsCompatible w Y) :
    IsCompatible w (X ∪ Y) := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact hx p h
  · exact hy p h

/- A set of stack starts represents the union of their outer and inner arcs.
   Recovering all starts from this union may add starts at joins. -/
lemma expanded_mono {f : ℕ × ℕ → ℕ × ℕ} (h : S ⊆ T) :
    S ∪ S.image f ⊆ T ∪ T.image f :=
  union_subset_union h (image_mono f h)

lemma expand_starts (hT : IsAdmissible n T) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let d := T.filter fun p => f p ∈ T
    d ∪ d.image f = T := by
  intro f d
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2
  · intro hp
    rcases hT.2 p hp with hi | ho
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hi⟩)
    · have hpos := (hT.1.1 p hp).1
      have he : f (p.1 - 1, p.2 + 1) = p := by
        apply Prod.ext <;> simp only [f] <;> omega
      exact mem_union_right _ (mem_image.mpr
        ⟨_, mem_filter.mpr ⟨ho, he.symm ▸ hp⟩, he⟩)

lemma expanded_admissible :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    IsStructure n (S ∪ S.image f) → IsAdmissible n (S ∪ S.image f) := by
  intro f h
  refine ⟨h, ?_⟩
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · left
    exact mem_union_right _ (mem_image_of_mem f hp)
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    right
    have hq' : q ∈ S ∪ S.image f := mem_union_left _ hq
    have hpos := (h.1 q hq').2.1
    have he : ((f q).1 - 1, (f q).2 + 1) = q := by
      apply Prod.ext <;> simp only [f] <;> omega
    rw [he]
    exact hq'

lemma realized_starts :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    S ∪ S.image f ⊆ T → S ⊆ T.filter fun p => f p ∈ T := by
  intro f h p hp
  exact mem_filter.mpr ⟨h (mem_union_left _ hp),
    h (mem_union_right _ (mem_image_of_mem f hp))⟩

lemma expand_union {f : ℕ × ℕ → ℕ × ℕ} :
    (X ∪ Y) ∪ (X ∪ Y).image f = (X ∪ X.image f) ∪ (Y ∪ Y.image f) := by
  rw [image_union]
  ac_rfl

lemma expand_individually {f : ℕ × ℕ → ℕ × ℕ}
    (hx : IsStructure n (X ∪ X.image f)) (hy : IsStructure n (Y ∪ Y.image f))
    (h : ∀ q ∈ Y, IsStructure n (insert q X ∪ (insert q X).image f)) :
    IsStructure n ((X ∪ Y) ∪ (X ∪ Y).image f) := by
  rw [expand_union]
  apply union_structure hx hy
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact ⟨_, h p hp, expanded_mono (subset_insert _ _),
      mem_union_left _ (mem_insert_self _ _)⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact ⟨_, h q hq, expanded_mono (subset_insert _ _),
      mem_union_right _ (mem_image_of_mem f (mem_insert_self _ _))⟩

open scoped Classical

lemma blockers_mono (n : ℕ) (D : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ) :
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    Monotone (fun A => D.filter fun q => ¬ IsStructure n (U (insert q A))) := by
  intro U A B h p hp
  obtain ⟨hd, hn⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hd, fun hB =>
    hn (sub_structure hB (expanded_mono (insert_subset_insert p h)))⟩

/-- All unblocked target starts can be retained simultaneously. -/
lemma retain_unblocked (f : ℕ × ℕ → ℕ × ℕ) :
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let N := D.filter fun q => ¬ IsStructure n (U (insert q S))
    IsStructure n (U S) → IsStructure n (U D) →
    IsCompatible w (U S) → IsCompatible w (U D) →
    IsStructure n (U (S ∪ (D \ N))) ∧ IsCompatible w (U (S ∪ (D \ N))) := by
  intro U N hs hd cs cd
  have hr : U (D \ N) ⊆ U D := expanded_mono sdiff_subset
  constructor
  · apply expand_individually hs (sub_structure hd hr)
    intro q hq
    obtain ⟨hqd, hqn⟩ := mem_sdiff.mp hq
    by_contra hb
    exact hqn (mem_filter.mpr ⟨hqd, hb⟩)
  · dsimp only [U]
    rw [expand_union]
    exact union_compatible cs (sub_compatible cd hr)

/-- A design strictly expands each feasible nonempty family of outside starts
    into target starts that it blocks. -/
lemma strict_expansion (ht : IsAdmissible n T) (hw : IsDesign n w T) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let d := fun A : Finset (ℕ × ℕ) => A.filter fun p => f p ∈ A
    let N := fun A => (d T).filter fun q => ¬ IsStructure n (U (insert q A))
    ∀ A, A.Nonempty → Disjoint A (d T) → IsStructure n (U A) →
      IsCompatible w (U A) → A.card < (N A).card := by
  intro f U d N A ha had hs hc
  have he : U (d T) = T := expand_starts ht
  have ht' : IsStructure n (U (d T)) := he.symm ▸ ht.1
  have hc' : IsCompatible w (U (d T)) := he.symm ▸ hw.1
  let R := d T \ N A
  obtain ⟨hb, hbc⟩ := retain_unblocked f hs ht' hc hc'
  have hab : A ∪ R ⊆ d (U (A ∪ R)) := realized_starts (Subset.refl _)
  have hne : U (A ∪ R) ≠ T := by
    intro h
    obtain ⟨p, hp⟩ := ha
    rw [h] at hab
    exact disjoint_left.mp had hp (hab (mem_union_left R hp))
  have hl : (d (U (A ∪ R))).card < (d T).card :=
    hw.2 _ (expanded_admissible hb) hbc hne
  have hcard := (card_le_card hab).trans_lt hl
  have hd : Disjoint A R := had.mono_right sdiff_subset
  rw [card_union_of_disjoint hd] at hcard
  have hn : N A ⊆ d T := filter_subset _ _
  have hr : R.card = (d T).card - (N A).card := card_sdiff_of_subset hn
  omega

/-- The outside starts of a rival block only target starts missing from that rival. -/
lemma design_of_expansion (ht : IsAdmissible n T) (hw : IsCompatible w T) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let d := fun A : Finset (ℕ × ℕ) => A.filter fun p => f p ∈ A
    let N := fun A => (d T).filter fun q => ¬ IsStructure n (U (insert q A))
    (∀ A, A.Nonempty → Disjoint A (d T) → IsStructure n (U A) →
      IsCompatible w (U A) → A.card < (N A).card) → IsDesign n w T := by
  intro f U d N h
  refine ⟨hw, ?_⟩
  intro B hb hc hne
  change (d B).card < (d T).card
  by_contra! hle
  let A := d B \ d T
  have ha : A.Nonempty := by
    apply sdiff_nonempty.mpr
    intro hsub
    have e := eq_of_subset_of_card_le hsub hle
    have eB : U (d B) = B := expand_starts hb
    have eT : U (d T) = T := expand_starts ht
    exact hne (eB.symm.trans ((congrArg U e).trans eT))
  have exp : U (d B) = B := expand_starts hb
  have hsub : A ⊆ d B := sdiff_subset
  have hu : U A ⊆ B := (expanded_mono hsub).trans_eq exp
  have hlt := h A ha sdiff_disjoint (sub_structure hb.1 hu) (sub_compatible hc hu)
  have hn : N A ⊆ d T \ d B := by
    intro q hq
    obtain ⟨hqt, hblock⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨hqt, fun hqb => hblock ?_⟩
    exact sub_structure hb.1 ((expanded_mono (insert_subset hqb hsub)).trans_eq exp)
  have hdiff : (d B \ d T).card < (d T \ d B).card := hlt.trans_le (card_le_card hn)
  have h₁ := card_sdiff_add_card_inter (d B) (d T)
  have h₂ := card_sdiff_add_card_inter (d T) (d B)
  rw [inter_comm] at h₂
  omega

/-- In a smallest violation, either one outside start blocks at most one
    target start, or the sizes agree. In the latter case with at least two
    starts, each blocks at least two targets and removing any one leaves
    the whole set of blocked targets unchanged. -/
lemma smallest_violation {α β : Type} [DecidableEq α] {N : Finset α → Finset β}
    (hm : Monotone N) {s : Finset α} (hs : s.Nonempty) (h : (N s).card ≤ s.card) :
    ∃ a ⊆ s, a.Nonempty ∧
      ((a.card = 1 ∧ (N a).card ≤ 1) ∨
       (1 < a.card ∧ (N a).card = a.card ∧
        ∀ x ∈ a, 2 ≤ (N {x}).card ∧ N (a.erase x) = N a)) := by
  let bad := s.powerset.filter fun b => b.Nonempty ∧ (N b).card ≤ b.card
  have hb : s ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hs, h⟩
  obtain ⟨a, ha, hmin⟩ := bad.exists_min_image card ⟨s, hb⟩
  obtain ⟨hsub, hne, hle⟩ := mem_filter.mp ha
  have has := mem_powerset.mp hsub
  have smaller : ∀ b ⊆ a, b.Nonempty → b.card < a.card → b.card < (N b).card := by
    intro b hba hnb hlt
    by_contra! hge
    exact hlt.not_ge (hmin b (mem_filter.mpr ⟨mem_powerset.mpr (hba.trans has), hnb, hge⟩))
  refine ⟨a, has, hne, ?_⟩
  have hpos := card_pos.mpr hne
  by_cases h1 : a.card = 1
  · left
    exact ⟨h1, by omega⟩
  have hlarge : 1 < a.card := by omega
  have erase_ge : ∀ x ∈ a, a.card ≤ (N (a.erase x)).card := by
    intro x hx
    have hc := card_erase_of_mem hx
    have hlt := smaller (a.erase x) (erase_subset _ _) (card_pos.mp (by omega)) (by omega)
    omega
  obtain ⟨x, hx⟩ := hne
  have hge := (erase_ge x hx).trans (card_le_card (hm (erase_subset _ _)))
  right
  refine ⟨hlarge, le_antisymm hle hge, ?_⟩
  intro y hy
  constructor
  · have hl := smaller {y} (singleton_subset_iff.mpr hy) (singleton_nonempty y)
      (by simpa only [card_singleton] using hlarge)
    simpa only [card_singleton, Nat.lt_iff_add_one_le] using hl
  · exact eq_of_subset_of_card_le (hm (erase_subset _ _)) (hle.trans (erase_ge y hy))

lemma obstruction_test (ht : IsAdmissible n T) (hc : IsCompatible w T) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let D := T.filter fun p => f p ∈ T
    let N := fun A => D.filter fun q => ¬ IsStructure n (U (insert q A))
    IsDesign n w T ↔
    ∀ A : Finset (ℕ × ℕ), Disjoint A D → IsStructure n (U A) →
      A.card ≤ max 1 D.card →
      ((A.card = 1 ∧ (N A).card ≤ 1) ∨
       (1 < A.card ∧ (N A).card = A.card ∧
        ∀ x ∈ A, 2 ≤ (N {x}).card ∧ N (A.erase x) = N A)) →
      ¬ IsCompatible w (U A) := by
  intro f U D N
  constructor
  · intro hw A hd hs _ ho hca
    have hn : A.Nonempty := card_pos.mp (by rcases ho with h | h <;> omega)
    have hlt : A.card < (N A).card := strict_expansion ht hw A hn hd hs hca
    rcases ho with h | h <;> omega
  · intro h
    apply design_of_expansion ht hc
    intro A hn hd hs hca
    by_contra! hle
    have hm : Monotone N := blockers_mono n D f
    obtain ⟨B, hb, _, ho⟩ := smallest_violation hm hn hle
    have hub : U B ⊆ U A := expanded_mono hb
    have hbound : B.card ≤ max 1 D.card := by
      have hN : (N B).card ≤ D.card := card_le_card (filter_subset _ _)
      rcases ho with h | h <;> omega
    exact h B (hd.mono_left hb) (sub_structure hs hub) hbound ho (sub_compatible hca hub)

/- The four symbols form a path. Its edges are exactly the pairs crossing
   a bipartition with at least one endpoint in the two internal vertices. -/
lemma path_rule (a b : Base) :
    CanPair a b ↔
      ((a = Base.A ∨ a = Base.G) ↔ ¬ (b = Base.A ∨ b = Base.G)) ∧
      ((a = Base.G ∨ a = Base.U) ∨ (b = Base.G ∨ b = Base.U)) := by
  cases a <;> cases b <;> simp [CanPair]

lemma realizes_cuts (C B : Finset ℕ) :
    ∃ w : ℕ → Base, ∀ i j, CanPair (w i) (w j) ↔
      (i ∈ C ↔ j ∉ C) ∧ (i ∈ B ∨ j ∈ B) := by
  let w := fun i => if i ∈ C then (if i ∈ B then Base.G else Base.A)
                    else (if i ∈ B then Base.U else Base.C)
  refine ⟨w, ?_⟩
  intro i j
  rw [path_rule]
  have side (k : ℕ) : (w k = Base.A ∨ w k = Base.G) ↔ k ∈ C := by
    by_cases h : k ∈ C <;> by_cases q : k ∈ B <;> simp [w, h, q]
  have cover (k : ℕ) : (w k = Base.G ∨ w k = Base.U) ↔ k ∈ B := by
    by_cases h : k ∈ C <;> by_cases q : k ∈ B <;> simp [w, h, q]
  rw [side, side, cover, cover]

lemma endpoint_injective {pick : ℕ × ℕ → ℕ} (ht : IsStructure n T)
    (hs : ∀ p ∈ T, pick p = p.1 ∨ pick p = p.2) : Set.InjOn pick ↑T := by
  intro p hp q hq he
  by_contra hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht.2.1 p hp q hq hn
  rcases hs p hp with h | h <;> rcases hs q hq with k | k <;> rw [h, k] at he
  · exact h₁ he
  · exact h₂ he
  · exact h₃ he
  · exact h₄ he

lemma cover_bound {B : Finset ℕ} (ht : IsStructure n T)
    (h : ∀ p ∈ T, p.1 ∈ B ∨ p.2 ∈ B) : T.card ≤ B.card := by
  let pick := fun p : ℕ × ℕ => if p.1 ∈ B then p.1 else p.2
  apply card_le_card_of_injOn pick
  · intro p hp
    change pick p ∈ B
    by_cases he : p.1 ∈ B
    · simpa only [pick, if_pos he] using he
    · simpa only [pick, if_neg he] using (h p hp).resolve_left he
  · apply endpoint_injective ht
    intro p _
    dsimp only [pick]
    split <;> simp

/-- Thin an arbitrary cover of a matching to exactly one endpoint per arc. -/
lemma thin_cover (ht : IsStructure n T) (P : ℕ → Prop)
    (h : ∀ p ∈ T, P p.1 ∨ P p.2) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 n ∧ B.card = T.card ∧
      (∀ i ∈ B, P i) ∧ ∀ p ∈ T, (p.1 ∈ B ↔ p.2 ∉ B) := by
  let pick := fun p : ℕ × ℕ => if P p.1 then p.1 else p.2
  have hpick : ∀ p ∈ T, pick p = p.1 ∨ pick p = p.2 := by
    intro p _
    dsimp only [pick]
    split <;> simp
  refine ⟨T.image pick, ?_, card_image_of_injOn (endpoint_injective ht hpick), ?_, ?_⟩
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
    have hq' := ht.1 q hq
    apply mem_Icc.mpr
    rcases hpick q hq with h | h <;> omega
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
    by_cases he : P q.1
    · simpa only [pick, if_pos he] using he
    · simpa only [pick, if_neg he] using (h q hq).resolve_left he
  · intro p hp
    have he (i : ℕ) (hi : i = p.1 ∨ i = p.2) :
        i ∈ T.image pick ↔ pick p = i := by
      constructor
      · intro hmem
        obtain ⟨q, hq, eq⟩ := mem_image.mp hmem
        by_cases e : p = q
        · exact e.symm ▸ eq
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ht.2.1 p hp q hq e
        rcases hpick q hq with h | h <;> rcases hi with k | k <;> omega
      · exact fun h => mem_image.mpr ⟨p, hp, h⟩
    rw [he p.1 (Or.inl rfl), he p.2 (Or.inr rfl)]
    have hl := (ht.1 p hp).2.1
    rcases hpick p hp with h | h <;> omega

lemma cover_of_cut {i j : ℕ} {B : Finset ℕ} (h : i ∈ B ↔ j ∉ B) :
    i ∈ B ∨ j ∈ B := by
  by_cases hj : j ∈ B
  · exact Or.inr hj
  · exact Or.inl (h.mpr hj)

/-- Every design has a normal form described by two cuts of the target.
    The second cut is a minimum vertex cover of the target matching. -/
lemma normalize_design (ht : IsAdmissible n T) (hw : IsDesign n w T) :
    ∃ C B : Finset ℕ, C ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧ B.card = T.card ∧
      (∀ p ∈ T, (p.1 ∈ C ↔ p.2 ∉ C) ∧ (p.1 ∈ B ↔ p.2 ∉ B)) ∧
      ∃ v, IsDesign n v T ∧ ∀ i j, CanPair (v i) (v j) ↔
        (i ∈ C ↔ j ∉ C) ∧ (i ∈ B ∨ j ∈ B) := by
  let side := fun i => w i = Base.A ∨ w i = Base.G
  let core := fun i => w i = Base.G ∨ w i = Base.U
  let C := (Icc 1 n).filter side
  have hc {i : ℕ} (h : 1 ≤ i ∧ i ≤ n) : i ∈ C ↔ side i :=
    ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨mem_Icc.mpr h, hi⟩⟩
  have eq {A : Finset (ℕ × ℕ)} (ha : IsStructure n A) (p : ℕ × ℕ) (hp : p ∈ A) :
      CanPair (w p.1) (w p.2) ↔ (p.1 ∈ C ↔ p.2 ∉ C) ∧ (core p.1 ∨ core p.2) := by
    obtain ⟨h₁, hl, h₂⟩ := ha.1 p hp
    rw [hc ⟨h₁, by omega⟩, hc ⟨by omega, h₂⟩]
    exact path_rule _ _
  have ok (p : ℕ × ℕ) (hp : p ∈ T) := (eq ht.1 p hp).mp (hw.1 p hp)
  obtain ⟨B, hb, hbcard, hcore, hbcut⟩ := thin_cover ht.1 core (fun p hp => (ok p hp).2)
  obtain ⟨v, hv⟩ := realizes_cuts C B
  refine ⟨C, B, filter_subset _ _, hb, hbcard, fun p hp =>
    ⟨(ok p hp).1, hbcut p hp⟩, v, ⟨?_, ?_⟩, hv⟩
  · intro p hp
    exact (hv _ _).mpr ⟨(ok p hp).1, cover_of_cut (hbcut p hp)⟩
  · intro A ha hva hne
    apply hw.2 A ha _ hne
    intro p hp
    obtain ⟨he, h⟩ := (hv _ _).mp (hva p hp)
    exact (eq ha.1 p hp).mpr ⟨he, h.imp (hcore _) (hcore _)⟩

/-- A compatible exchange including all retained starts cannot use more
    distinct arcs than the target when the cover has minimum size. -/
lemma retained_bound {B : Finset ℕ} (hsize : B.card = T.card)
    (ht : IsAdmissible n T) (hc : IsCompatible w T)
    (hcover : ∀ i j, CanPair (w i) (w j) → i ∈ B ∨ j ∈ B) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let D := T.filter fun p => f p ∈ T
    let N := D.filter fun q => ¬ IsStructure n (U (insert q S))
    IsStructure n (U S) → IsCompatible w (U S) →
      (U (S ∪ (D \ N))).card ≤ T.card := by
  intro f U D N hs hw
  have he : U D = T := expand_starts ht
  have hd : IsStructure n (U D) := he.symm ▸ ht.1
  have cd : IsCompatible w (U D) := he.symm ▸ hc
  obtain ⟨hb, hbc⟩ := retain_unblocked f hs hd hw cd
  exact (cover_bound hb (fun p hp => hcover _ _ (hbc p hp))).trans_eq hsize

/-- The obstructions in this finite two-cut problem are computed solely from
    the target, independently of the cuts. -/
theorem design_iff_two_cuts (ht : IsAdmissible n T) :
    let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
    let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
    let D := T.filter fun p => f p ∈ T
    let N := fun A => D.filter fun q => ¬ IsStructure n (U (insert q A))
    (∃ w, IsDesign n w T) ↔
    ∃ C B : Finset ℕ, C ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧ B.card = T.card ∧
      (∀ p ∈ T, (p.1 ∈ C ↔ p.2 ∉ C) ∧ (p.1 ∈ B ↔ p.2 ∉ B)) ∧
      ∀ A : Finset (ℕ × ℕ), Disjoint A D → IsStructure n (U A) →
        A.card ≤ max 1 D.card → (U (A ∪ (D \ N A))).card ≤ T.card →
        ((A.card = 1 ∧ (N A).card ≤ 1) ∨
         (1 < A.card ∧ (N A).card = A.card ∧
          ∀ x ∈ A, 2 ≤ (N {x}).card ∧ N (A.erase x) = N A)) →
        ∃ p ∈ U A, (p.1 ∈ C ↔ p.2 ∈ C) ∨ (p.1 ∉ B ∧ p.2 ∉ B) := by
  intro f U D N
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨C, B, hc, hb, hsize, hcut, v, hv, he⟩ := normalize_design ht hw
    refine ⟨C, B, hc, hb, hsize, hcut, ?_⟩
    intro A hd ha hmax _ hkind
    apply Classical.byContradiction
    intro hno
    apply (obstruction_test ht hv.1).mp hv A hd ha hmax hkind
    intro p hp
    apply (he p.1 p.2).mpr
    have hn : ¬ ((p.1 ∈ C ↔ p.2 ∈ C) ∨ (p.1 ∉ B ∧ p.2 ∉ B)) :=
      fun h => hno ⟨p, hp, h⟩
    tauto
  · rintro ⟨C, B, _, _, hsize, hcut, htest⟩
    obtain ⟨w, he⟩ := realizes_cuts C B
    have hc : IsCompatible w T := by
      intro p hp
      exact (he _ _).mpr ⟨(hcut p hp).1, cover_of_cut (hcut p hp).2⟩
    refine ⟨w, (obstruction_test ht hc).mpr ?_⟩
    intro A hd ha hmax hkind hw
    have hcard := retained_bound hsize ht hc (fun i j h => ((he i j).mp h).2) ha hw
    obtain ⟨p, hp, hbad⟩ := htest A hd ha hmax hcard hkind
    have hgood := (he _ _).mp (hw p hp)
    tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7b65c3c158e386ee493a3429c0543e19c02ea56/proofs/mo-432689.lean#L3269-L3320 (via LTS Wiki)
-- Adapted to dependent pairs. The encoding is shared by the two steps.
/-- Transfer from unary 3-SAT to an arbitrary binary language. The encoding
    follows the Cook–Levin development in the accepted proof of mo-432689. -/
def H1 : Prop :=
  let Lit := fun m => Fin m × Bool
  let Formula := Σ m : ℕ, List (Lit m × Lit m × Lit m)
  let unary := fun k : ℕ => List.replicate k true ++ [false]
  let code := fun φ : Formula => unary φ.1 ++ φ.2.flatMap fun c =>
    unary c.1.1.val ++ unary (cond c.1.2 1 0) ++
    unary c.2.1.1.val ++ unary (cond c.2.1.2 1 0) ++
    unary c.2.2.1.val ++ unary (cond c.2.2.2 1 0)
  let sat := fun φ : Formula => ∃ τ : Fin φ.1 → Bool, ∀ c ∈ φ.2,
    τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2
  ∀ L : List Bool → Prop, (∃ g : Formula → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime code id g) ∧
    ∀ φ, sat φ ↔ L (g φ)) → NPHard L

/-- Construct the finite cut instances. The eligible exchanges depend only
    on the target matching. A cut assignment must exclude each exchange by
    a monochromatic arc in C or by an arc missed by B. -/
def H2 : Prop :=
  let Lit := fun m => Fin m × Bool
  let Formula := Σ m : ℕ, List (Lit m × Lit m × Lit m)
  let unary := fun k : ℕ => List.replicate k true ++ [false]
  let code := fun φ : Formula => unary φ.1 ++ φ.2.flatMap fun c =>
    unary c.1.1.val ++ unary (cond c.1.2 1 0) ++
    unary c.2.1.1.val ++ unary (cond c.2.1.2 1 0) ++
    unary c.2.2.1.val ++ unary (cond c.2.2.2 1 0)
  let sat := fun φ : Formula => ∃ τ : Fin φ.1 → Bool, ∀ c ∈ φ.2,
    τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2
  ∃ g : Formula → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime code id g) ∧
    ∀ φ, ∃ (n : ℕ) (L : List (ℕ × ℕ)),
      g φ = encInstance n L ∧ L.Nodup ∧ IsAdmissible n L.toFinset ∧
      let T := L.toFinset
      let f := fun p : ℕ × ℕ => (p.1 + 1, p.2 - 1)
      let U := fun A : Finset (ℕ × ℕ) => A ∪ A.image f
      let D := T.filter fun p => f p ∈ T
      let N := fun A => D.filter fun q => ¬ IsStructure n (U (insert q A))
      sat φ ↔ ∃ C B : Finset ℕ, C ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧ B.card = T.card ∧
        (∀ p ∈ T, (p.1 ∈ C ↔ p.2 ∉ C) ∧ (p.1 ∈ B ↔ p.2 ∉ B)) ∧
        ∀ A : Finset (ℕ × ℕ), Disjoint A D → IsStructure n (U A) →
          A.card ≤ max 1 D.card → (U (A ∪ (D \ N A))).card ≤ T.card →
          ((A.card = 1 ∧ (N A).card ≤ 1) ∨
           (1 < A.card ∧ (N A).card = A.card ∧
            ∀ x ∈ A, 2 ≤ (N {x}).card ∧ N (A.erase x) = N A)) →
          ∃ p ∈ U A, (p.1 ∈ C ↔ p.2 ∈ C) ∨ (p.1 ∉ B ∧ p.2 ∉ B)

theorem main : H1 → H2 → type_of% @OMA.S_rna_design_stacking_np_hard.main := by
  intro h₁ h₂
  left
  apply h₁
  obtain ⟨g, hg, h⟩ := h₂
  refine ⟨g, hg, ?_⟩
  intro φ
  obtain ⟨n, L, e, hl, ht, he⟩ := h φ
  rw [e, on_valid_input hl ht]
  exact Iff.trans he (design_iff_two_cuts ht).symm

end OMA.R_rna_design_stacking_np_hard_R1
